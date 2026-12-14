import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local tests for 3-colouring, independent of the depth of the search. -/
namespace D2

abbrev Color := Fin 3
abbrev Pins (V : Type) := Set (V × Color)

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ ⦃x y⦄, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x
  diam : ∀ ⦃x y⦄, x ≠ y → ¬ adj x y → ∃ z, adj z x ∧ adj z y

variable {V : Type} (G : Graph V)
def put (P : Pins V) (v : V) (c : Color) : Pins V := insert (v,c) P

structure Closed (A : Pins V) : Prop where
  single : ∀ {x i j}, (x,i) ∈ A → (x,j) ∈ A → i = j
  proper : ∀ {x y i}, G.adj x y → (x,i) ∈ A → (y,i) ∈ A → False
  force : ∀ {x y z i j k}, G.adj z x → G.adj z y → (x,i) ∈ A → (y,j) ∈ A →
    i ≠ j → i ≠ k → j ≠ k → (z,k) ∈ A

/-- U passes exactly when there is a consistent forced closure. -/
def U (P : Pins V) := ∃ A, P ⊆ A ∧ Closed G A

/-- The additional pass through every possible single-vertex question. -/
def L (P : Pins V) := U G P ∧ ∀ t : V, ∃ i : Color, U G (put P t i)
def dom (P : Pins V) (x : V) (i : Color) := L G (put P x i)
def Full (P : Pins V) (x : V) := ∀ i : Color, dom G P x i

def Proper (f : V → Color) := ∀ ⦃x y⦄, G.adj x y → f x ≠ f y
def Ext (P : Pins V) (f : V → Color) := ∀ ⦃x i⦄, (x,i) ∈ P → f x = i
def Sol (P : Pins V) := ∃ f, Proper G f ∧ Ext P f

variable {G} {P Q A : Pins V}

theorem put_sub {v : V} {i : Color} (h : P ⊆ Q) : put P v i ⊆ put Q v i :=
  Set.insert_subset_insert h

theorem sub_put (P : Pins V) (v : V) (i : Color) : P ⊆ put P v i :=
  Set.subset_insert _ _

theorem mem_put (P : Pins V) (v : V) (i : Color) : (v,i) ∈ put P v i :=
  Set.mem_insert _ _

theorem U.down (h : U G Q) (s : P ⊆ Q) : U G P := by
  obtain ⟨A,ha,hc⟩ := h
  exact ⟨A,s.trans ha,hc⟩

theorem L.down (h : L G Q) (s : P ⊆ Q) : L G P := by
  refine ⟨h.1.down s, fun t => ?_⟩
  obtain ⟨i,hi⟩ := h.2 t
  exact ⟨i,hi.down (put_sub s)⟩

theorem Full.down {x : V} (h : Full G Q x) (s : P ⊆ Q) : Full G P x :=
  fun i => L.down (h i) (put_sub s)

theorem full_not_fixed {x : V} {i : Color} (h : Full G P x) (he : (x,i) ∈ P) : False := by
  have hx (j : Color) : j = i := by
    obtain ⟨_,hs,hc⟩ := (h j).1
    exact hc.single (hs (mem_put P x j)) (hs (sub_put P x j he))
  exact (show (0 : Color) ≠ 1 by decide) ((hx 0).trans (hx 1).symm)

theorem third_color {i j k m : Color} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hmi : m ≠ i) (hmj : m ≠ j) : m = k := by
  revert i j k m
  decide

theorem Proper.closed {f : V → Color} (h : Proper G f) :
    Closed G {p | f p.1 = p.2} := by
  constructor
  · exact fun hx hy => Eq.trans (Eq.symm hx) hy
  · exact fun e hx hy => h e (Eq.trans hx (Eq.symm hy))
  · intro x y z i j k ex ey hx hy hij hik hjk
    change f x = i at hx
    change f y = j at hy
    subst i j
    exact third_color hij hik hjk (h ex) (h ey)

theorem Ext.put_of {f : V → Color} (e : Ext P f) (v : V) :
    Ext (put P v (f v)) f := by
  rintro x i (h|h)
  · cases h
    rfl
  · exact e h

theorem Ext.to_U {f : V → Color} (e : Ext P f) (h : Proper G f) : U G P :=
  ⟨_,fun ⦃a⦄ ha => e (x := a.1) (i := a.2) ha, h.closed⟩

theorem Ext.to_L {f : V → Color} (e : Ext P f) (h : Proper G f) : L G P :=
  ⟨e.to_U h, fun x => ⟨f x,(e.put_of x).to_U h⟩⟩

theorem Sol.down (h : Sol G Q) (s : P ⊆ Q) : Sol G P := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun _ _ hx => he (s hx)⟩

end D2

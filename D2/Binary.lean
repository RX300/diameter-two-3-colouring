import D2.Propagation
import D2.Default

/-!
An optional self-contained implementation of the binary list decision step
using path consistency rather than invoking the standard 2-SAT theorem.
The relation includes diagonal pairs. One round only checks triples of
vertices over a fixed alphabet.
-/
namespace D2
open scoped Classical
noncomputable section

abbrev Table (V : Type) := Set ((V × Color) × (V × Color))
variable {V : Type}

def tighten (R : Table V) : Table V :=
  {p | p ∈ R ∧ ∀ x : V, ∃ i : Color,
    ((x,i),(x,i)) ∈ R ∧ (p.1,(x,i)) ∈ R ∧ ((x,i),p.1) ∈ R ∧
    (p.2,(x,i)) ∈ R ∧ ((x,i),p.2) ∈ R}

theorem tighten_sub (R : Table V) : tighten R ⊆ R := fun _ h => h.1

def Fits (R : Table V) (S : Finset V) (f : V → Color) :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ((x,f x),(y,f y)) ∈ R

def Binary (R : Table V) : Prop :=
  ∀ x i j k, ((x,i),(x,i)) ∈ R → ((x,j),(x,j)) ∈ R → ((x,k),(x,k)) ∈ R →
    i ≠ j → i ≠ k → j = k

def Diags (R : Table V) : Prop := ∀ x, ∃ i, ((x,i),(x,i)) ∈ R

theorem extend_at {R : Table V} (closed : tighten R = R) (bi : Binary R) (d : Diags R)
    (x : V) {S : Finset V} {f : V → Color} (hf : Fits R S f) :
    ∃ i, ((x,i),(x,i)) ∈ R ∧ ∀ y ∈ S,
      ((y,f y),(x,i)) ∈ R ∧ ((x,i),(y,f y)) ∈ R := by
  obtain ⟨i,hi⟩ := d x
  let ok (j : Color) (y : V) :=
    ((y,f y),(x,j)) ∈ R ∧ ((x,j),(y,f y)) ∈ R
  have support (y z : V) (hy : y ∈ S) (hz : z ∈ S) :
      ∃ j, ((x,j),(x,j)) ∈ R ∧ ok j y ∧ ok j z := by
    have q : ((y,f y),(z,f z)) ∈ tighten R := by rw [closed]; exact hf hy hz
    obtain ⟨j,hj,a,b,c,e⟩ := q.2 x
    exact ⟨j,hj,⟨a,b⟩,c,e⟩
  by_cases a : ∀ y ∈ S, ok i y
  · exact ⟨i,hi,a⟩
  push Not at a
  obtain ⟨y,hy,ny⟩ := a
  obtain ⟨j,hj,oy,_⟩ := support y y hy hy
  have ij : i ≠ j := by rintro rfl; exact ny oy
  refine ⟨j,hj,?_⟩
  intro z hz
  obtain ⟨k,hk,oy',oz⟩ := support y z hy hz
  have ik : i ≠ k := by rintro rfl; exact ny oy'
  rw [bi x i j k hi hj hk ij ik]
  exact oz

theorem binary_fits {R : Table V} (closed : tighten R = R) (bi : Binary R) (d : Diags R)
    (S : Finset V) : ∃ f, Fits R S f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Fits]⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨i,di,ok⟩ := extend_at closed bi d x hf
    let g := fun y : V => if y = x then i else f y
    have gx : g x = i := by simp [g]
    have ge {y : V} (hy : y ∈ S) : g y = f y := by
      have ne : y ≠ x := fun h => hx (h ▸ hy)
      simp [g,ne]
    refine ⟨g,?_⟩
    intro u v hu hv
    rcases Finset.mem_insert.mp hu with e1|huS <;>
      rcases Finset.mem_insert.mp hv with e2|hvS
    · rw [e1,e2,gx]; exact di
    · rw [e1,gx,ge hvS]; exact (ok v hvS).2
    · rw [e2,gx,ge huS]; exact (ok u huS).1
    · rw [ge huS,ge hvS]; exact hf huS hvS

variable [Fintype V]

theorem Fits.all_rounds {R : Table V} {f : V → Color} (h : Fits R Finset.univ f)
    (n : ℕ) : Fits (tighten^[n] R) Finset.univ f := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro x y hx hy
    exact ⟨ih hx hy,fun z =>
      let hz := Finset.mem_univ z
      ⟨f z,ih hz hz,ih hx hz,ih hz hx,ih hy hz,ih hz hy⟩⟩

def reduceTable (R : Table V) := tighten^[9 * (Fintype.card V)^2] R

theorem reduce_closed (R : Table V) : tighten (reduceTable R) = reduceTable R := by
  have e : Fintype.card ((V × Color) × (V × Color)) = 9 * (Fintype.card V)^2 := by
    simp [Color]
    ring
  unfold reduceTable
  rw [← e]
  exact down_fix tighten tighten_sub R

theorem table_sub (R : Table V) : reduceTable R ⊆ R := by
  suffices ∀ n : ℕ, tighten^[n] R ⊆ R from this _
  intro n
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tighten_sub _).trans ih

theorem binary_iff (R : Table V) (h : Binary R) :
    (∃ f, Fits R Finset.univ f) ↔ Diags (reduceTable R) := by
  constructor
  · rintro ⟨f,hf⟩ x
    have k : Fits (reduceTable R) Finset.univ f := hf.all_rounds _
    exact ⟨f x,k (Finset.mem_univ x) (Finset.mem_univ x)⟩
  · intro hd
    have s := table_sub R
    have hb : Binary (reduceTable R) := fun x i j k hi hj hk => h x i j k (s hi) (s hj) (s hk)
    obtain ⟨f,hf⟩ := binary_fits (reduce_closed R) hb hd Finset.univ
    exact ⟨f,fun _ _ hx hy => s (hf hx hy)⟩

end
end D2

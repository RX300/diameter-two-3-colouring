import D2.Basic

/-! The auxiliary family only depends on tests on at most two additional pins
and on adjacencies in the original graph. -/

namespace D2
variable {V : Type} (G : Graph V)

def pairPass (P : Pins V) (x y : V) (i j : Color) :=
  L G (put (put P x i) y j)

def Loose (P : Pins V) (x y : V) :=
  ∀ i j : Color, i ≠ j → pairPass G P x y i j ∨ pairPass G P x y j i

/-- At most two points of the set lie in any open neighbourhood. -/
def Thin (S : Finset V) :=
  ∀ ⦃r x y z : V⦄, x ∈ S → y ∈ S → z ∈ S →
    G.adj r x → G.adj r y → G.adj r z → x ≠ y → x ≠ z → y ≠ z → False

structure Free (P : Pins V) (S : Finset V) : Prop where
  full : ∀ ⦃x⦄, x ∈ S → Full G P x
  indep : ∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ G.adj x y
  loose : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → Loose G P x y
  thin : Thin G S

variable {G} {P Q : Pins V} {S T : Finset V} {x y : V}

theorem pp_swap {i j : Color} (h : pairPass G P x y i j) :
    pairPass G P y x j i := by
  unfold pairPass put at *
  rwa [Set.insert_comm]

theorem Loose.symm (h : Loose G P x y) : Loose G P y x := by
  intro i j hij
  rcases h j i hij.symm with h'|h'
  · exact Or.inl (pp_swap h')
  · exact Or.inr (pp_swap h')

theorem Free.down (h : Free G Q S) (s : P ⊆ Q) (st : T ⊆ S) : Free G P T := by
  refine ⟨fun _ hx => (h.full (st hx)).down s,
    fun _ _ hx hy => h.indep (st hx) (st hy), ?_, ?_⟩
  · intro x y hx hy hne i j hij
    exact (h.loose (st hx) (st hy) hne i j hij).imp
      (fun a => L.down a (put_sub (put_sub s))) (fun a => L.down a (put_sub (put_sub s)))
  · intro r x y z hx hy hz
    exact h.thin (st hx) (st hy) (st hz)

theorem free_empty : Free G P (∅ : Finset V) := by
  constructor
  · simp
  · simp
  · simp
  · simp [Thin]

theorem Thin.sub (h : Thin G S) (st : T ⊆ S) : Thin G T := by
  intro r x y z hx hy hz
  exact h (st hx) (st hy) (st hz)

theorem Thin.no_rainbow (h : Thin G S) {r x y z : V} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (ex : G.adj r x) (ey : G.adj r y) (ez : G.adj r z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z :=
  Classical.byContradiction (fun hne => h hx hy hz ex ey ez hxy hxz hne)

end D2

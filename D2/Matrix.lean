import D2.Algorithm

/-! Front end for a raw Boolean adjacency matrix, using the standard order
and finite enumeration of Fin n. Invalid matrices return false. -/
namespace D2.Matrix
abbrev Adjacency (n : ℕ) := Fin n → Fin n → Bool
variable {n : ℕ} (A : Adjacency n)

def Valid : Prop :=
  (∀ x, A x x = false) ∧ (∀ x y, A x y = A y x) ∧
  (∀ x y, x ≠ y → A x y = true ∨ ∃ z, A z x = true ∧ A z y = true)

instance : Decidable (Valid A) := by unfold Valid; infer_instance

def graph (h : Valid A) : Graph (Fin n) where
  adj x y := A x y = true
  symm := by
    intro x y e
    exact (h.2.1 y x).trans e
  loopless := by
    intro x
    simp [h.1 x]
  diam := by
    intro x y ne miss
    exact (h.2.2 x y ne).resolve_left miss

instance (h : Valid A) : DecidableRel (graph A h).adj :=
  fun x y => inferInstanceAs (Decidable (A x y = true))

def decide3 : Bool := if h : Valid A then Compute.solve (graph A h) else false

def nodes : ℕ := if h : Valid A then Compute.nodes (graph A h) else 0

/-- The problem in elementary matrix notation. No proof of a graph property
is required as input to the Boolean algorithm. -/
theorem decide3_iff :
    decide3 A = true ↔ Valid A ∧
      ∃ f : Fin n → Fin 3, ∀ x y, A x y = true → f x ≠ f y := by
  unfold decide3
  split
  next h =>
    rw [Compute.solve_correct,and_iff_right h]
    exact exists_congr fun f => Iff.rfl
  next h => simp [h]

theorem bound (h : Valid A) (hn : 0 < n) :
    Run (graph A h) ∅ (decide3 A) (nodes A) ∧ nodes A < nodeBound n := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold decide3 nodes
  rw [dite_eq_left h,dite_eq_left h]
  exact ⟨Compute.solve_run _, by simpa only [Fintype.card_fin] using Compute.solve_bound (graph A h)⟩

end D2.Matrix

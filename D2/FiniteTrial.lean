import D2.FiniteTests

/-! Executable finite-table decision for binary trials. -/
namespace D2.Compute
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) [DecidableRel G.adj]

def permitted (P : State V) (d : V → Color) (x : V) (i : Color) : Bool :=
  if isFull G P x then decide (i = d x) else checkL G (add P x i)

@[simp] theorem permitted_spec (P : State V) (d : V → Color) (x : V) (i : Color) :
    permitted G P d x i = true ↔ allow G P d x i := by
  unfold permitted
  by_cases h : Full G P x <;> simp [h,allow,dom]

def enabled (P : State V) (S : Finset V) (x : V) : Bool :=
  !isFull G P x || decide (x ∈ S)

@[simp] theorem enabled_spec (P : State V) (S : Finset V) (x : V) :
    enabled G P S x = true ↔ active G P S x := by
  simp [enabled,active,← Bool.not_eq_true]

def genTable (P : State V) (d : V → Color) (S : Finset V) : Entries V :=
  let allowed := saveBits fun p : V × Color => permitted G P d p.1 p.2
  let activated := saveBits (enabled G P S)
  let ok := getBit allowed
  let act := getBit activated
  univ.filter fun q =>
    ok q.1 = true ∧ ok q.2 = true ∧
    (act q.1.1 = true → act q.2.1 = true →
      G.adj q.1.1 q.2.1 → q.1.2 ≠ q.2.2)

@[simp] theorem genTable_spec (P : State V) (d : V → Color) (S : Finset V) :
    (↑(genTable G P d S) : Table V) = table G P d S := by
  ext
  simp [genTable,table]

def trim (R : Entries V) : Entries V :=
  R.filter fun p => ∀ x : V, ∃ i : Color,
    ((x,i),(x,i)) ∈ R ∧ (p.1,(x,i)) ∈ R ∧ ((x,i),p.1) ∈ R ∧
    (p.2,(x,i)) ∈ R ∧ ((x,i),p.2) ∈ R

@[simp] theorem trim_spec (R : Entries V) :
    (↑(trim R) : Table V) = tighten R := by
  ext
  simp [trim,tighten]

theorem trim_iters (R : Entries V) (k : ℕ) :
    (↑(trim^[k] R) : Table V) = tighten^[k] (↑R) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',trim_spec,ih]

def test (P : State V) (d : V → Color) (S : Finset V) : Bool :=
  let R := steps trim (9 * (Fintype.card V)^2) (genTable G P d S)
  decide (∀ x, ∃ i, ((x,i),(x,i)) ∈ R)

theorem test_spec (P : State V) (d : V → Color) (S : Finset V) (h : S ⊆ fullSet G P) :
    test G P d S = true ↔ Trial G P d S := by
  rw [fullSet_spec] at h
  rw [Trial_iff G P d S h]
  simp only [test,steps_spec,decide_eq_true_eq]
  unfold reduceTable
  rw [← genTable_spec G P d S,← trim_iters]
  rfl

end D2.Compute

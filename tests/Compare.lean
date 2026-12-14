import D2

namespace Independent
open D2.Matrix

/-- An exact diameter-two graph has a distance-two pair and every other pair
is at distance 0, 1 or 2.  For an undirected matrix, here we take the
common-neighbour witness in path order x -> z -> y. -/
def ExactTwo {n : Nat} (A : Adjacency n) :=
  (∀ x, A x x = false) ∧ (∀ x y, A x y = A y x) ∧
  (∀ x y, x = y ∨ A x y = true ∨ ∃ z, A x z = true ∧ A z y = true) ∧
  ∃ x y, x ≠ y ∧ A x y = false

theorem valid_of_exact {n : Nat} {A : Adjacency n} (ha : ExactTwo A) : Valid A := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro x y ne
  rcases (ha.2.2.1 x y).resolve_left ne with e|⟨z,h,k⟩
  · exact Or.inl e
  · exact Or.inr ⟨z,(ha.2.1 z x).trans h,k⟩

theorem original_decision {n : Nat} (A : Adjacency n) (ha : ExactTwo A) :
    (decide3 A = true ↔ ∃ f : Fin n → Fin 3, ∀ x y, A x y = true → f x ≠ f y) ∧
    nodes A < 2 * (2 * n)^78 * (n + 1)^75 := by
  have h := valid_of_exact ha
  obtain ⟨x, _⟩ := ha.2.2.2
  refine ⟨(decide3_iff A).trans (and_iff_right h), ?_⟩
  have bb := (bound A h (Nat.zero_lt_of_lt x.isLt)).2
  simpa only [D2.nodeBound, ← pow_mul, Nat.mul_assoc, Nat.reduceMul] using bb

#print axioms original_decision

def directed (n mask : Nat) : Adjacency n :=
  fun i j => mask.testBit (n * i.val + j.val)

def simpleUndirected (n mask : Nat) : Adjacency n :=
  fun i j =>
    let a := min i.val j.val
    let b := max i.val j.val
    i != j && mask.testBit (b*(b-1)/2+a)


def reference (n : Nat) (A : Adjacency n) : Bool :=
  let vs := List.finRange n
  vs.all (fun i => !A i i) &&
  vs.all (fun i => vs.all (fun j => A i j == A j i)) &&
  vs.all (fun i => vs.all (fun j => i == j || A i j ||
    vs.any (fun k => A i k && A k j))) &&
  (List.range (3^n)).any (fun code =>
    vs.all (fun i => vs.all (fun j => !A i j ||
      (code / (3^i.val) % 3) != (code / (3^j.val) % 3))))

def compareAnswers (n count : Nat) (build : Nat → Adjacency n) :
    Nat × Nat × Nat := Id.run do
  let mut yes := 0
  let mut bad := 0
  for m in [0:count] do
    let A := build m
    let result := decide3 A
    if result then yes := yes+1
    if reference n A != result then bad := bad+1
  return (count,yes,bad)

#eval compareAnswers 0 1 (directed 0)
#eval compareAnswers 1 2 (directed 1)
#eval compareAnswers 2 16 (directed 2)
#eval compareAnswers 3 512 (directed 3)
#eval compareAnswers 4 65536 (directed 4)
end Independent

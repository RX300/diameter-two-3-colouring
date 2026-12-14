import D2

/-! Run with "lake env lean tests/Examples.lean" from the project root.
These computations are separate from the universal proofs. -/
namespace Demo
open D2.Matrix

def clique (n : ℕ) : Adjacency n := fun x y => x != y

def cycle (n : ℕ) : Adjacency n := fun x y =>
  (x.val + 1) % n == y.val || (y.val + 1) % n == x.val

def wheel : Adjacency 6 := fun x y =>
  if x.val == 5 || y.val == 5 then x != y
  else (x.val + 1) % 5 == y.val || (y.val + 1) % 5 == x.val

#eval ("empty", decide3 (clique 0))
#eval ("K1", decide3 (clique 1))
#eval ("K2", decide3 (clique 2), nodes (clique 2))
#eval ("K3", decide3 (clique 3))
#eval ("K4", decide3 (clique 4), nodes (clique 4))
#eval ("C5", decide3 (cycle 5))
#eval ("wheel on C5", decide3 wheel)
#eval ("C6 outside promise", decide (Valid (cycle 6)))
#eval ("loop outside promise", decide3 (n := 1) fun _ _ => true)
end Demo

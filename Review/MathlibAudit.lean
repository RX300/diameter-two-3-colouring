import D2
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
Interface with Mathlib. A graph is a Mathlib SimpleGraph, vertices can be
labelled by any equivalence with Fin n. We use extended diameter for the
at-most-two promise because an ordinary natural-valued diameter can be zero on
disconnected graphs. The statement about ordinary diameter *equal* to two
needs no extra connectedness hypothesis.
-/

namespace Review
open SimpleGraph

variable {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V)

/-- Encodes only adjacency. No colouring or other certificate is supplied. -/
def encode : Fin n → Fin n → Bool := fun i j => decide (G.Adj (e i) (e j))

theorem valid_iff_ediam :
    D2.Matrix.Valid (encode G e) ↔ G.ediam ≤ 2 := by
  rw [SimpleGraph.ediam_le_iff]
  constructor
  · intro h x y
    by_contra! hfar
    obtain ⟨hne,hmiss,hempty⟩ := SimpleGraph.two_lt_edist_iff.mp hfar
    rcases h.2.2 (e.symm x) (e.symm y)
        (fun eq => hne (e.symm.injective eq)) with hadj | ⟨k,h1,h2⟩
    · exact hmiss (by simpa [encode] using hadj)
    · have a : G.Adj (e k) x := by simpa [encode] using h1
      have b : G.Adj (e k) y := by simpa [encode] using h2
      exact Set.not_nonempty_iff_eq_empty.mpr hempty
        ⟨e k, G.mem_commonNeighbors.mpr ⟨a.symm,b.symm⟩⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      simp [encode]
    · intro i j
      apply Bool.eq_iff_iff.mpr
      simpa only [encode, decide_eq_true_eq] using G.adj_comm (e i) (e j)
    · intro i j ne
      by_cases a : G.Adj (e i) (e j)
      · exact Or.inl (by simp [encode,a])
      have hex : (G.commonNeighbors (e i) (e j)).Nonempty := by
        by_contra miss
        exact (not_lt.mpr (h (e i) (e j))) (SimpleGraph.two_lt_edist_iff.mpr
          ⟨fun eq => ne (e.injective eq),a,Set.not_nonempty_iff_eq_empty.mp miss⟩)
      obtain ⟨t,ht⟩ := hex
      obtain ⟨hi,hj⟩ := G.mem_commonNeighbors.mp ht
      exact Or.inr ⟨e.symm t,by simp [encode,hi.symm],by simp [encode,hj.symm]⟩

theorem exact_spec :
    D2.Matrix.decide3 (encode G e) = true ↔ G.ediam ≤ 2 ∧ G.Colorable 3 := by
  rw [D2.Matrix.decide3_iff,valid_iff_ediam]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨f,h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => f (e.symm x)) ?_⟩
    intro x y a
    exact h _ _ (by simp [encode,a])
  · rintro ⟨g⟩
    refine ⟨fun i => g (e i),fun i j a => ?_⟩
    exact g.valid (by simpa only [encode,decide_eq_true_eq] using a)

theorem ediam_two {W : Type*} {H : SimpleGraph W} (hd : H.diam = 2) :
    H.ediam = 2 := by
  have hnt := SimpleGraph.ediam_ne_top_of_diam_ne_zero (G := H)
    (by rw [hd]; decide)
  rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hnt,hd]
  simp

/-- Diameter-two promise. The two graph-theoretic predicates here are from
Mathlib. The output and call-count functions are from D2.Matrix. -/
theorem diameter_two_spec (hd : G.diam = 2) :
    (D2.Matrix.decide3 (encode G e) = true ↔ G.Colorable 3) ∧
    D2.Matrix.nodes (encode G e) < 2 * ((2*n)^78 * (n+1)^75) := by
  have h2 : G.ediam ≤ 2 := (ediam_two hd).le
  have hpos : 0 < n := by
    obtain ⟨x,y,ne⟩ := SimpleGraph.nontrivial_of_diam_ne_zero (G := G)
      (by rw [hd]; decide)
    exact Nat.zero_lt_of_lt (e.symm x).isLt
  have hv := (valid_iff_ediam G e).mpr h2
  refine ⟨(exact_spec G e).trans (and_iff_right h2),?_⟩
  have hcount := (D2.Matrix.bound (encode G e) hv hpos).2
  simpa only [D2.nodeBound,← pow_mul] using hcount

#print axioms Review.valid_iff_ediam
#print axioms Review.exact_spec
#print axioms Review.diameter_two_spec
#check @Review.diameter_two_spec
end Review

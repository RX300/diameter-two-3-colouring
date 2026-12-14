import Review.TimeAudit

/-!
The strict, non-promise language. The base
decision procedure also accepts colourable complete graphs. A quadratic
precheck for a missing edge excludes the smaller diameters.
-/
namespace Review
open SimpleGraph
variable {n : ℕ} {V : Type*}

def hasGap (A : Fin n → Fin n → Bool) : Bool :=
  decide (∃ i j, i ≠ j ∧ A i j = false)

def strict (A : Fin n → Fin n → Bool) : Bool :=
  hasGap A && D2.Matrix.decide3 A

variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ≃ V)

theorem gap_iff :
    hasGap (encode G e) = true ↔ ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
  simp only [hasGap,encode,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨i,j,ne,h⟩
    exact ⟨e i,e j,fun eq => ne (e.injective eq),h⟩
  · rintro ⟨x,y,ne,h⟩
    exact ⟨e.symm x,e.symm y,fun eq => ne (e.symm.injective eq),by simpa using h⟩

/-- The iff applies to *all* simple graphs, without a diameter hypothesis.
In particular an edgeless or complete input is handled at every size. -/
theorem strict_spec :
    strict (encode G e) = true ↔ G.diam = 2 ∧ G.Colorable 3 := by
  rw [strict, Bool.and_eq_true, gap_iff, exact_spec]
  constructor
  · rintro ⟨⟨x,y,ne,hxy⟩,bound,col⟩
    have hx : (G.commonNeighbors x y).Nonempty := by
      by_contra h
      have far : 2 < G.edist x y := SimpleGraph.two_lt_edist_iff.mpr
        ⟨ne,hxy,Set.not_nonempty_iff_eq_empty.mp h⟩
      exact (not_lt.mpr ((SimpleGraph.edist_le_ediam (G := G)).trans bound)) far
    have pair := (SimpleGraph.edist_eq_two_iff (G := G)).mpr ⟨ne,hxy,hx⟩
    have he : G.ediam = 2 := le_antisymm bound
      (pair ▸ (SimpleGraph.edist_le_ediam (G := G) (u := x) (v := y)) : 2 ≤ G.ediam)
    exact ⟨by simp [SimpleGraph.diam,he],col⟩
  · rintro ⟨hd,col⟩
    have he := ediam_two hd
    refine ⟨?_,he.le,col⟩
    by_contra! hc
    have hlow : G.ediam ≤ 1 := by
      apply SimpleGraph.ediam_le_iff.mpr
      intro x y
      apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      by_cases ne : x = y
      · exact Or.inr ne
      · exact Or.inl (hc x y ne)
    rw [he] at hlow
    exact (by decide : ¬ (2 : ENat) ≤ 1) hlow

/-- Equivalent formulation using the standard chromatic number. -/
theorem strict_chromatic :
    strict (encode G e) = true ↔ G.diam = 2 ∧ G.chromaticNumber ≤ (↑(3 : ℕ) : ENat) := by
  rw [strict_spec, SimpleGraph.chromaticNumber_le_iff_colorable]

#print axioms Review.strict_spec
#print axioms Review.strict_chromatic
#check @Review.strict_spec
#check @Review.strict_chromatic

end Review

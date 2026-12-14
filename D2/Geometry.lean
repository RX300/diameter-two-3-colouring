import D2.Free

/-! Two short chains of common neighbours. All neighbourhood bounds refer to
the original graph, including vertices outside the free set. -/
namespace D2
open Finset
variable {V : Type} {G : Graph V} {P : Pins V} {B : Finset V}

structure Link (G : Graph V) (t u v a d : V) : Prop where
  at₁ : G.adj a t
  au : G.adj a u
  da : G.adj d a
  dv : G.adj d v

theorem Thin.at_most_two (h : Thin G B) {D : Finset V} (ds : D ⊆ B)
    {r : V} (hd : ∀ x ∈ D, G.adj r x) : D.card ≤ 2 := by
  by_contra! h3
  obtain ⟨x,hx,y,hy,z,hz,h1,h2,h3'⟩ := two_lt_card.mp h3
  exact h (ds hx) (ds hy) (ds hz) (hd x hx) (hd y hy) (hd z hz) h1 h2 h3'

/-- Among four candidates with at most one outgoing exclusion per candidate
there are two candidates that do not exclude each other. -/
theorem avoidPair {T : Finset V} (ht : 4 ≤ T.card) (E : V → V → Prop)
    (one : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → E x y → E x z → y = z) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ E u v ∧ ¬ E v u := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  let J := T.erase x
  have hj : 3 ≤ J.card := by
    dsimp [J]
    rw [card_erase_of_mem hx]
    omega
  have hd : (J.filter (E x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,eu⟩ := mem_filter.mp hu
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    obtain ⟨n1,hu⟩ := mem_erase.mp hu
    obtain ⟨n2,hv⟩ := mem_erase.mp hv
    exact one x hx u hu v hv n1.symm n2.symm eu ev
  have hs := card_filter_add_card_filter_not (s := J) (E x)
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp
    (show 1 < (J.filter fun a => ¬ E x a).card by omega)
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  obtain ⟨n1,hu⟩ := mem_erase.mp hu
  obtain ⟨n2,hv⟩ := mem_erase.mp hv
  by_cases e1 : E u x
  · by_cases e2 : E v x
    · exact ⟨u,hu,v,hv,uv,fun e => n2 (one u hu v hv x hx uv n1 e e1),
        fun e => n1 (one v hv u hu x hx uv.symm n2 e e2)⟩
    · exact ⟨x,hx,v,hv,n2.symm,ev,e2⟩
  · exact ⟨x,hx,u,hu,n1.symm,eu,e1⟩

theorem twoLinks (h : Free G P B) (hs : 6 ≤ B.card) (t : V) :
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧
    ∃ a b d e, Link G t u v a d ∧ Link G t v u b e := by
  classical
  let bad := fun x => x = t ∨ G.adj t x
  let T := B.filter (fun x => ¬ bad x)
  have hbad : (B.filter bad).card ≤ 2 := by
    by_cases ht : t ∈ B
    · have : (B.filter bad).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx,ex⟩ := mem_filter.mp hx
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        exact (ex.resolve_right (h.indep ht hx)).trans
          (ey.resolve_right (h.indep ht hy)).symm
      omega
    · apply h.thin.at_most_two (filter_subset _ _) (r := t)
      intro x hx
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      exact ex.resolve_left (fun eq => ht (eq ▸ hx))
  have ht : 4 ≤ T.card := by
    have e := card_filter_add_card_filter_not (s := B) bad
    dsimp [T]
    omega
  have tb : T ⊆ B := filter_subset _ _
  have cw : ∀ x, ∃ w, x ∈ T → G.adj w t ∧ G.adj w x := by
    intro x
    by_cases hx : x ∈ T
    · have h1 := (mem_filter.mp hx).2
      obtain ⟨w,hw⟩ := G.diam (fun teq => h1 (Or.inl teq.symm)) (fun e => h1 (Or.inr e))
      exact ⟨w,fun _ => hw⟩
    · exact ⟨t,fun mem => (hx mem).elim⟩
  choose w hw using cw
  have one : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z →
      G.adj (w x) y → G.adj (w x) z → y = z := by
    intro x hx y hy z hz h1 h2 e1 e2
    exact h.thin.no_rainbow (tb hx) (tb hy) (tb hz) (hw x hx).2 e1 e2 h1 h2
  obtain ⟨u,hu,v,hv,uv,eu,ev⟩ := avoidPair ht (fun x y => G.adj (w x) y) one
  have out : ∀ x ∈ T, ∀ y ∈ B, w x ≠ y := by
    intro x hx y hy eq
    exact h.indep (show w x ∈ B by rw [eq]; exact hy) (tb hx) (hw x hx).2
  obtain ⟨d,da,dv⟩ := G.diam (out u hu v (tb hv)) eu
  obtain ⟨e,eb,eu'⟩ := G.diam (out v hv u (tb hu)) ev
  exact ⟨u,tb hu,v,tb hv,uv,w u,w v,d,e,
    ⟨(hw u hu).1,(hw u hu).2,da,dv⟩,
    ⟨(hw v hv).1,(hw v hv).2,eb,eu'⟩⟩

end D2

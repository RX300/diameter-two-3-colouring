import D2.Markers

/-! If the same set survives two assignments to x, then adjoining x gives a
free set at the parent. This packages all obstructions to adjoining x. -/
namespace D2
open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {P : Pins V} {S : Finset V}
  {r x y z : V} {i j : Color}

theorem avoids_fixed (h : Full G (put P x i) y) : ¬ G.adj x y := by
  intro exy
  obtain ⟨_,s,hc⟩ := (h i).1
  exact hc.proper exy (s (sub_put _ _ _ (mem_put _ _ _))) (s (mem_put _ _ _))

theorem overlap_two :
    ∀ i j p q : Color, i ≠ j → p ≠ q → i = p ∨ i = q ∨ j = p ∨ j = q := by decide

theorem add_loose (ne : i ≠ j) (hi : Full G (put P x i) y)
    (hj : Full G (put P x j) y) : Loose G P x y := by
  intro p q pq
  rcases overlap_two i j p q ne pq with rfl|rfl|rfl|rfl
  · exact Or.inl (hi q)
  · exact Or.inr (hi p)
  · exact Or.inl (hj q)
  · exact Or.inr (hj p)

theorem three_block (ex : G.adj r x) (ey : G.adj r y) (ez : G.adj r z) (d : Bool) :
    ¬ pairPass G (put P x i) y z (alt i d) (alt i (!d)) := by
  intro h
  obtain ⟨A,s,hc⟩ := h.1
  have hz := s (mem_put _ _ _)
  have sy := (sub_put _ _ _).trans s
  have hy := sy (mem_put _ _ _)
  have hx := sy (sub_put _ _ _ (mem_put _ _ _))
  have hr : (r,i) ∈ A := hc.force ey ez hy hz (alt_flip i d) (alt_ne _ _) (alt_ne _ _)
  exact hc.proper ex hr hx

theorem survives_two (h : Full G P x) (ne : i ≠ j)
    (hi : Free G (put P x i) S) (hj : Free G (put P x j) S) :
    Free G P (insert x S) := by
  have h0 := hi.down (sub_put P x i) (Finset.Subset.refl S)
  have block (r u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (ex : G.adj r x) (eu : G.adj r u) (ev : G.adj r v) (uv : u ≠ v) : False := by
    rcases hi.loose hu hv uv _ _ (alt_flip i false) with h1|h1
    · exact three_block ex eu ev false h1
    · exact three_block ex eu ev true h1
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | haS
    · exact h
    · exact h0.full haS
  · intro a b ha hb e
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
    · exact G.loopless _ e
    · exact avoids_fixed (hi.full hbS) e
    · exact avoids_fixed (hi.full haS) (G.symm e)
    · exact h0.indep haS hbS e
  · intro a b ha hb ab
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
    · exact (ab rfl).elim
    · exact add_loose ne (hi.full hbS) (hj.full hbS)
    · exact (add_loose ne (hi.full haS) (hj.full haS)).symm
    · exact h0.loose haS hbS ab
  · intro r a b d ha hb hd ea eb ed ab ad bd
    rcases mem_insert.mp ha with rfl | haS
    · exact block r b d (mem_of_mem_insert_of_ne hb ab.symm)
        (mem_of_mem_insert_of_ne hd ad.symm) ea eb ed bd
    rcases mem_insert.mp hb with rfl | hbS
    · exact block r a d haS (mem_of_mem_insert_of_ne hd bd.symm) eb ea ed ad
    rcases mem_insert.mp hd with rfl | hdS
    · exact block r a b haS hbS ed ea eb ab
    exact h0.thin haS hbS hdS ea eb ed ab ad bd

end D2

import D2.Markers

/-! This potential is used solely in the proof of the tree size. -/
namespace D2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} (G : Graph V)

def Family (P : Pins V) (c : Color) (S : Finset (Marker V)) :=
  ∀ ⦃m n⦄, m ∈ S → n ∈ S → m ≠ n → Sep G P c m n

variable {G} {P Q : Pins V} {c : Color}

/-- Choose two copies for every marker. Distinct pairs of sources are separated
using the child test, while a single source uses its own parent test. -/
theorem doubleFamily {S : Finset (Marker V)} (h : Family G Q c S)
    (ps : P ⊆ Q) {B : Finset V} (hb : Free G P B) (hs : 6 ≤ B.card)
    (hp : ∀ x ∈ B, (x,c) ∈ Q) :
    ∃ S' : Finset (Marker V), Family G P c S' ∧ S'.card = S.card * 2 := by
  choose f g hf hg hfg using doubleMarker hb hs hp
  let F := fun (a : Marker V × Bool) => if a.2 then g a.1 else f a.1
  let T := S ×ˢ (univ : Finset Bool)
  have cp (m : Marker V × Bool) : Copies G Q c m.1 (F m) := by
    dsimp [F]
    split
    · exact hg _
    · exact hf _
  have diff : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Sep G P c (F x) (F y) := by
    intro x hx y hy ne
    by_cases he : x.1 = y.1
    · obtain ⟨x,i⟩ := x
      obtain ⟨y,j⟩ := y
      change x = y at he
      subst y
      cases i <;> cases j
      · exact (ne rfl).elim
      · exact hfg x
      · exact (hfg x).symm
      · exact (ne rfl).elim
    · exact (h (mem_product.mp hx).1 (mem_product.mp hy).1 he).copy ps (cp x) (cp y)
  refine ⟨T.image F,?_,?_⟩
  · intro a b ha hb' nab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    exact diff x hx y hy (fun hxy => nab (congrArg F hxy))
  · have inj : Set.InjOn F T := by
      intro x hx y hy eq
      exact Classical.byContradiction fun n => (diff x hx y hy n).ne eq
    rw [card_image_iff.mpr inj]
    simp [T]

variable [Fintype V]

def rank (G : Graph V) (P : Pins V) (c : Color) :=
  (univ.filter (Family G P c)).sup Finset.card

theorem rank_le : rank G P c ≤ 2 * Fintype.card V := by
  refine Finset.sup_le (fun s _ => (card_le_univ s).trans ?_)
  simp [Marker, Fintype.card_prod, Nat.mul_comm]

theorem family_rank {S : Finset (Marker V)} (h : Family G P c S) :
    S.card ≤ rank G P c :=
  le_sup (s := univ.filter (Family G P c)) (f := Finset.card)
    (mem_filter.mpr ⟨mem_univ S,h⟩)

theorem attain (G : Graph V) (P : Pins V) (c : Color) :
    ∃ s, Family G P c s ∧ rank G P c = s.card := by
  have he : (univ.filter (Family G P c)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Family]⟩⟩
  obtain ⟨s,hs,e⟩ := exists_mem_eq_sup _ he Finset.card
  exact ⟨s,(mem_filter.mp hs).2,e⟩

theorem rank_pos [Nonempty V] : 0 < rank G P c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have h : Family G P c {(x,true)} := by simp [Family]
  change 1 ≤ _
  simpa using family_rank h

theorem rank_mono (ps : P ⊆ Q) : rank G Q c ≤ rank G P c := by
  obtain ⟨s,hs,e⟩ := attain G Q c
  rw [e]
  exact family_rank fun _ _ hx hy hxy => (hs hx hy hxy).down ps

theorem rank_halves (ps : P ⊆ Q) {B : Finset V} (hb : Free G P B)
    (hs : 6 ≤ B.card) (hp : ∀ x ∈ B, (x,c) ∈ Q) :
    2 * rank G Q c ≤ rank G P c := by
  obtain ⟨s,h,e⟩ := attain G Q c
  obtain ⟨t,ht,te⟩ := doubleFamily h ps hb hs hp
  rw [e,Nat.mul_comm,← te]
  exact family_rank ht

end
end D2

import D2.Default
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Fin

/-! Legal node expansions, their exhaustiveness, and their exact meaning.
The set of children is explicit. No potential based on markers occurs in a rule. -/
namespace D2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {P Q : Pins V} {W T : Finset V} {d : V → Color}

def paint (P : Pins V) (W : Finset V) (f : W → Color) : Pins V :=
  P ∪ {p | ∃ h : p.1 ∈ W, f ⟨p.1,h⟩ = p.2}

def batch (P : Pins V) (W : Finset V) : Finset (Pins V) :=
  univ.image (paint P W)

def alts (P : Pins V) (d : V → Color) (T : Finset V) : Finset (Pins V) :=
  (T ×ˢ (univ : Finset Bool)).image fun p => put P p.1 (alt (d p.1) p.2)

theorem batch_size (P : Pins V) (hw : W.card = 16) : (batch P W).card ≤ 3^16 := by
  refine card_image_le.trans ?_
  simp [Color, hw]

theorem alts_size (P : Pins V) (d : V → Color) (ht : T.card ≤ 2) :
    (alts P d T).card ≤ 4 := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_bool]
  omega

theorem batch_sub (h : Q ∈ batch P W) : P ⊆ Q := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact Set.subset_union_left

theorem alts_mem (h : Q ∈ alts P d T) :
    ∃ x ∈ T, ∃ i : Color, i ≠ d x ∧ Q = put P x i := by
  obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,(mem_product.mp hx).1,alt (d x) b,alt_ne (d x) b,rfl⟩

theorem six_same (h : Q ∈ batch P W) (hw : W.card = 16) :
    ∃ c : Color, ∃ B ⊆ W, 6 ≤ B.card ∧ ∀ x ∈ B, (x,c) ∈ Q := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  let g (x : V) : Color := if hx : x ∈ W then f ⟨x,hx⟩ else 0
  have s := sum_card_fiberwise_eq_card_filter W (univ : Finset Color) g
  simp only [mem_univ,filter_true, Fin.sum_univ_three,hw] at s
  have ex : ∃ c : Color, 6 ≤ (W.filter fun x => g x = c).card := by
    by_contra! hn
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    omega
  obtain ⟨c,hc⟩ := ex
  refine ⟨c,_,filter_subset _ _,hc,?_⟩
  intro x hx
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  exact Or.inr ⟨mx,by simpa [g,mx] using ex⟩

variable [Fintype V] {G : Graph V}

inductive Step (G : Graph V) (P : Pins V) : Bool → Finset (Pins V) → Prop where
  | big (W : Finset V) (hw : W.card = 16) (hf : Free G P W) :
      Step G P false (batch P W)
  | yes (hp : Small G P) (d : V → Color) (hd : Default G P d)
      (ht : Trial G P d (allFull G P)) : Step G P true ∅
  | split (hp : Small G P) (d : V → Color) (hd : Default G P d)
      (T : Finset V) (ht : T ⊆ allFull G P) (hc : T.card ≤ 2)
      (hn : ¬ Trial G P d T) : Step G P false (alts P d T)

theorem step_exists (G : Graph V) (P : Pins V) : ∃ a C, Step G P a C := by
  by_cases hs : Small G P
  · obtain ⟨d,hd⟩ := default_exists G P
    by_cases h : Trial G P d (allFull G P)
    · exact ⟨_,_,.yes hs d hd h⟩
    · obtain ⟨T,ht,tc,nt⟩ := small_conflict (fun _ hx => mem_allFull.mp hx) h
      exact ⟨_,_,.split hs d hd T ht tc nt⟩
  · unfold Small at hs
    push Not at hs
    obtain ⟨T,hf,ht⟩ := hs
    exact ⟨_,_,.big T ht hf⟩

theorem Step.correct {a : Bool} {C : Finset (Pins V)} (st : Step G P a C) :
    Sol G P ↔ a = true ∨ ∃ Q ∈ C, Sol G Q := by
  cases st with
  | big W hw hf =>
    constructor
    · rintro ⟨f,hf',he⟩
      let g : W → Color := fun x => f x
      refine Or.inr ⟨paint P W g,mem_image.mpr ⟨g,mem_univ _,rfl⟩,f,hf',?_⟩
      intro x i hx
      rcases hx with h|⟨_,e⟩
      · exact he h
      · exact e
    · rintro (e|⟨Q,hq,sq⟩)
      · cases e
      · exact sq.down (batch_sub hq)
  | yes _ _ _ ht =>
    exact ⟨fun _ => Or.inl rfl,fun _ => all_trial_sol ht⟩
  | split _ d _ T _ _ hn =>
    constructor
    · rintro ⟨f,hf,he⟩
      have bad : ¬ ∀ x ∈ T, f x = d x := fun h => hn (he.trial hf h)
      push Not at bad
      obtain ⟨x,hx,ne⟩ := bad
      have h : ∃ b, alt (d x) b = f x := by
        rcases all_colors (d x) (f x) with e|e|e
        · exact ⟨false,e.symm⟩
        · exact ⟨true,e.symm⟩
        · exact (ne e).elim
      obtain ⟨b,hb⟩ := h
      refine Or.inr ⟨put P x (f x),?_,f,hf,he.put_of x⟩
      exact mem_image.mpr ⟨(x,b),mem_product.mpr ⟨hx,mem_univ _⟩,congrArg (put P x) hb⟩
    · rintro (e|⟨Q,hq,sq⟩)
      · cases e
      · obtain ⟨x,_,i,_,rfl⟩ := alts_mem hq
        exact sq.down (sub_put P x i)

end
end D2

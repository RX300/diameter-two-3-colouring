import D2.Basic

/-!
A direct finite computation of U. Iterate one parallel round of forced colours
3|V| times. Only triples of vertices and triples of colours are queried per round.
-/
namespace D2
open scoped Classical
noncomputable section

theorem iter_fix {α : Type} (f : α → α) (a : α) (μ : α → ℕ)
    (strict : ∀ x, f x ≠ x → μ (f x) < μ x) (k : ℕ) (ha : μ a ≤ k) :
    f (f^[k] a) = f^[k] a := by
  induction k generalizing a with
  | zero =>
    simp only [Function.iterate_zero_apply]
    by_contra e
    have t := strict a e
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : f a = a
    · rw [h]
      rw [← Function.iterate_succ_apply' f k a,Function.iterate_succ_apply,h]
    · have t := strict a h
      exact ih (f a) (by omega)

variable {α : Type} [Fintype α]

theorem strict_card {A B : Set α} (s : A ⊆ B) (ne : A ≠ B) :
    A.toFinset.card < B.toFinset.card := by
  by_contra! h
  exact ne (Set.toFinset_inj.mp
    (Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr s) h))

theorem up_fix (f : Set α → Set α) (s : ∀ A, A ⊆ f A) (A : Set α) :
    f (f^[Fintype.card α] A) = f^[Fintype.card α] A := by
  apply iter_fix _ _ (fun B : Set α => Fintype.card α - B.toFinset.card)
  · intro B ne
    have h := strict_card (s B) (Ne.symm ne)
    have h' := (f B).toFinset.card_le_univ
    omega
  · exact Nat.sub_le _ _

theorem down_fix (f : Set α → Set α) (s : ∀ A, f A ⊆ A) (A : Set α) :
    f (f^[Fintype.card α] A) = f^[Fintype.card α] A :=
  iter_fix f A (fun B : Set α => B.toFinset.card)
    (fun B ne => strict_card (s B) ne) _ A.toFinset.card_le_univ

variable {V : Type} (G : Graph V)

def grow (A : Pins V) : Pins V :=
  A ∪ {p | ∃ x y i j, G.adj p.1 x ∧ G.adj p.1 y ∧
    (x,i) ∈ A ∧ (y,j) ∈ A ∧ i ≠ j ∧ i ≠ p.2 ∧ j ≠ p.2}

def Clean (A : Pins V) :=
  (∀ ⦃x i j⦄, (x,i) ∈ A → (x,j) ∈ A → i = j) ∧
  (∀ ⦃x y i⦄, G.adj x y → (x,i) ∈ A → (y,i) ∈ A → False)

theorem grow_incl (A : Pins V) : A ⊆ grow G A := Set.subset_union_left

theorem grows (A : Pins V) (n : ℕ) : A ⊆ (grow G)^[n] A := by
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow_incl _ _)

variable {G}
theorem Closed.grow_sub {A P : Pins V} (h : Closed G A) (ps : P ⊆ A) (n : ℕ) :
    (grow G)^[n] P ⊆ A := by
  induction n with
  | zero => exact ps
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro ⟨z,k⟩ (hp | ⟨x,y,i,j,ex,ey,hx,hy,ne,ik,jk⟩)
    · exact ih hp
    · exact h.force ex ey (ih hx) (ih hy) ne ik jk

variable [Fintype V]

def saturate (G : Graph V) (P : Pins V) := (grow G)^[3 * Fintype.card V] P

theorem grow_stable (G : Graph V) (P : Pins V) :
    grow G (saturate G P) = saturate G P := by
  have e : Fintype.card (V × Color) = 3 * Fintype.card V := by
    simp [Color, Nat.mul_comm]
  unfold saturate
  rw [← e]
  exact up_fix _ (grow_incl G) P

theorem U_iff (G : Graph V) (P : Pins V) : U G P ↔ Clean G (saturate G P) := by
  constructor
  · rintro ⟨A,pa,ha⟩
    have s : saturate G P ⊆ A := ha.grow_sub pa _
    exact ⟨fun _ _ _ h k => ha.single (s h) (s k),
      fun _ _ _ e h k => ha.proper e (s h) (s k)⟩
  · rintro ⟨s,p⟩
    refine ⟨saturate G P,grows G P _,fun h k => s h k,fun e h k => p e h k,?_⟩
    intro x y z i j k ex ey hx hy ne ik jk
    rw [← grow_stable G P]
    exact Or.inr ⟨x,y,i,j,ex,ey,hx,hy,ne,ik,jk⟩

end
end D2

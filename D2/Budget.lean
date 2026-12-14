import D2.Step
import D2.Rank

/-! Two independent resources pay for the two types of branching. -/
namespace D2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (G : Graph V) (P : Pins V)

def decode (a : Fin 15 → Option V) : Finset V :=
  univ.filter fun v => ∃ i, a i = some v

theorem count_le : countF G P ≤ (Fintype.card V + 1)^15 := by
  have surj : Set.SurjOn (decode (V := V)) (↑(univ : Finset (Fin 15 → Option V)))
      (↑(smallSets G P)) := by
    intro S hS
    have h15 : Fintype.card S ≤ Fintype.card (Fin 15) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact (mem_small.mp hS).1
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h15
    let a (i : Fin 15) : Option V :=
      if h : ∃ x, e x = i then some (h.choose : V) else none
    refine ⟨a,mem_univ _,?_⟩
    ext x
    simp only [decode,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      unfold a at hi
      split at hi
      · cases hi
        exact Subtype.property _
      · cases hi
    · intro hx
      let y : S := ⟨x,hx⟩
      have he : ∃ z, e z = e y := ⟨y,rfl⟩
      refine ⟨e y,?_⟩
      dsimp [a]
      rw [dite_eq_left he,e.injective he.choose_spec]
  have h := card_le_card_of_surjOn decode surj
  unfold countF
  simpa using h

def ranks := rank G P 0 * rank G P 1 * rank G P 2
def budget := (ranks G P)^26 * (countF G P)^5

theorem budget_le : budget G P ≤ ((2 * Fintype.card V)^3)^26 *
    ((Fintype.card V + 1)^15)^5 := by
  unfold budget ranks
  have hr (c : Color) := rank_le (G := G) (P := P) (c := c)
  rw [show (2 * Fintype.card V)^3 = (2 * Fintype.card V) *
      (2 * Fintype.card V) * (2 * Fintype.card V) by ring]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul (hr _) (hr _)) (hr _)) _)
    (Nat.pow_le_pow_left (count_le G P) _)

theorem budget_pos [Nonempty V] : 0 < budget G P := by
  unfold budget ranks
  exact Nat.mul_pos (pow_pos (Nat.mul_pos (Nat.mul_pos rank_pos rank_pos) rank_pos) _)
      (pow_pos count_pos _)

variable {G P} {Q : Pins V}

theorem ranks_down (ps : P ⊆ Q) : ranks G Q ≤ ranks G P :=
  Nat.mul_le_mul (Nat.mul_le_mul (rank_mono ps) (rank_mono ps)) (rank_mono ps)

theorem ranks_half (ps : P ⊆ Q) {c : Color} (h : 2 * rank G Q c ≤ rank G P c) :
    2 * ranks G Q ≤ ranks G P := by
  have hr (i : Color) := rank_mono (G := G) (c := i) ps
  unfold ranks
  fin_cases c
  · rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul h (hr _)) (hr _)
  · rw [← Nat.mul_assoc,Nat.mul_left_comm 2 (rank G Q 0)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hr _) h) (hr _)
  · rw [Nat.mul_left_comm 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hr _) (hr _)) h

theorem pay_big {W : Finset V} (hw : W.card = 16) (hf : Free G P W)
    (hq : Q ∈ batch P W) : 3^16 * budget G Q ≤ budget G P := by
  obtain ⟨c,B,bw,bc,pin⟩ := six_same hq hw
  have ps := batch_sub hq
  have half := ranks_half ps (rank_halves ps (hf.down (Set.Subset.refl _) bw) bc pin)
  have he : 3^16 * (ranks G Q)^26 ≤ (ranks G P)^26 := by
    calc
      _ ≤ 2^26 * (ranks G Q)^26 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * ranks G Q)^26 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left half _
  unfold budget
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul he (Nat.pow_le_pow_left (count_mono ps) _)

theorem pay_split (hp : Small G P) {d : V → Color} (hd : Default G P d)
    {T : Finset V} (ht : T ⊆ allFull G P) (hq : Q ∈ alts P d T) :
    4 * budget G Q ≤ budget G P := by
  obtain ⟨x,hx,i,ne,rfl⟩ := alts_mem hq
  have b := default_bound hp hd (mem_allFull.mp (ht hx)) ne
  have he : 4 * (countF G (put P x i))^5 ≤ (countF G P)^5 := by
    have z := Nat.pow_le_pow_left b 5
    rw [mul_pow,mul_pow] at z
    omega
  unfold budget
  rw [Nat.mul_left_comm 4]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ranks_down (sub_put P x i)) _) he

theorem Step.pays {a : Bool} {C : Finset (Pins V)} (st : Step G P a C) :
    ∃ k : ℕ, 2 ≤ k ∧ C.card ≤ k ∧ ∀ Q ∈ C, k * budget G Q ≤ budget G P := by
  cases st with
  | big W hw hf => exact ⟨3^16,by decide,batch_size P hw,fun _ h => pay_big hw hf h⟩
  | yes => exact ⟨2,le_rfl,by simp,by simp⟩
  | split hp d hd T ht hc _ =>
    exact ⟨4,by decide,alts_size P d hc,fun _ h => pay_split hp hd ht h⟩
end
end D2

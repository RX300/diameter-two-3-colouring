import D2.Budget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every allowed execution has the correct answer and a polynomial number
of nodes. There exists an allowed execution for every state. -/
namespace D2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (G : Graph V)

/-- A full evaluation (no short circuit). The arguments following G are the
current pins, the Boolean answer, and the number of nodes including the root. -/
inductive Run : Pins V → Bool → ℕ → Prop where
  | node {P : Pins V} {a : Bool} {C : Finset (Pins V)} (st : Step G P a C)
      (answers : Pins V → Bool) (sizes : Pins V → ℕ)
      (runs : ∀ Q ∈ C, Run Q (answers Q) (sizes Q)) :
      Run P (a || decide (∃ Q ∈ C, answers Q = true)) (1 + ∑ Q ∈ C, sizes Q)

variable {G} {P : Pins V} {answer : Bool} {cost : ℕ}

theorem Run.correct (h : Run G P answer cost) : answer = true ↔ Sol G P := by
  induction h with
  | @node P a C st ans ns sub ih =>
    rw [st.correct,Bool.or_eq_true,decide_eq_true_eq]
    exact or_congr Iff.rfl (exists_congr fun q => and_congr_right (fun hq => ih q hq))

variable [Nonempty V]

theorem step_smaller {a : Bool} {C : Finset (Pins V)} (st : Step G P a C)
    {Q : Pins V} (hq : Q ∈ C) : budget G Q < budget G P := by
  obtain ⟨k,hk,_,pay⟩ := st.pays
  have h := (Nat.mul_le_mul_right (budget G Q) hk).trans (pay Q hq)
  have e := budget_pos G Q
  omega

theorem run_exists (G : Graph V) (P : Pins V) : ∃ a n, Run G P a n := by
  suffices h : ∀ k, ∀ R : Pins V, budget G R = k → ∃ a n, Run G R a n from h _ P rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R he
    obtain ⟨a,C,st⟩ := step_exists G R
    have ch (Q : Pins V) : ∃ b m, Q ∈ C → Run G Q b m := by
      by_cases hq : Q ∈ C
      · obtain ⟨b,m,r⟩ := ih (budget G Q) ((step_smaller st hq).trans_eq he) Q rfl
        exact ⟨b,m,fun _ => r⟩
      · exact ⟨false,0,fun h => (hq h).elim⟩
    choose ans ns hc using ch
    exact ⟨_,_,.node st ans ns hc⟩

theorem Run.cost_le (h : Run G P answer cost) : cost + 1 ≤ 2 * budget G P := by
  induction h with
  | @node P a C st ans ns sub ih =>
    obtain ⟨k,hk,ck,pay⟩ := st.pays
    by_cases hn : C.Nonempty
    · obtain ⟨R,hr,large⟩ := exists_max_image C ns hn
      have hsum : ∑ Q ∈ C, ns Q ≤ k * ns R := by
        calc
          _ ≤ ∑ _Q ∈ C, ns R := sum_le_sum (fun q hq => large q hq)
          _ = C.card * ns R := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ ck
      have h1 := Nat.mul_le_mul_left k (ih R hr)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2] at h1
      have h2 := Nat.mul_le_mul_left 2 (pay R hr)
      omega
    · have he := not_nonempty_iff_eq_empty.mp hn
      rw [he,sum_empty]
      have h1 := budget_pos G P
      omega

def nodeBound (n : ℕ) : ℕ := 2 * (((2 * n)^3)^26 * ((n+1)^15)^5)

theorem run_bound (h : Run G P answer cost) : cost < nodeBound (Fintype.card V) :=
  h.cost_le.trans (Nat.mul_le_mul_left 2 (budget_le G P))

/-- We decide the original, unpinned problem. V nonempty excludes just the
trivial empty graph. There is at least one run, and every legal run is correct
and meets the same polynomial upper bound on the number of search nodes. -/
theorem diameter_two (G : Graph V) :
    (∃ answer cost, Run G ∅ answer cost) ∧
    ∀ answer cost, Run G ∅ answer cost →
      (answer = true ↔ ∃ f : V → Color, Proper G f) ∧
      cost < nodeBound (Fintype.card V) := by
  refine ⟨run_exists G ∅,fun a n h => ⟨h.correct.trans ?_,run_bound h⟩⟩
  constructor
  · rintro ⟨f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,hf,by simp [Ext]⟩
end
end D2

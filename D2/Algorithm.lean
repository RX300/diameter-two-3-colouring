import D2.FiniteStep

/-! The executable algorithm uses only the adjacency predicate, vertex order
and finite enumerations. Its recursion counter starts at |V|+1. -/
namespace D2
open Finset

variable {V : Type} [Fintype V] {G : Graph V} {P Q : Pins V}

theorem Step.fewer_full {a : Bool} {C : Finset (Pins V)} (st : Step G P a C)
    (hq : Q ∈ C) : (allFull G Q).card < (allFull G P).card := by
  have sub : P ⊆ Q ∧ ∃ x ∈ allFull G P, ∃ i, (x,i) ∈ Q := by
    cases st with
    | big W hw hf =>
      have ps := batch_sub hq
      obtain ⟨f,_,rfl⟩ := mem_image.mp hq
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
      exact ⟨ps,x,mem_allFull.mpr (hf.full hx),f ⟨x,hx⟩,Or.inr ⟨hx,rfl⟩⟩
    | yes => simp at hq
    | split hp d hd T ht hc hn =>
      obtain ⟨x,hx,i,_,rfl⟩ := alts_mem hq
      exact ⟨sub_put P x i,x,ht hx,i,mem_put P x i⟩
  obtain ⟨ps,x,hx,i,hi⟩ := sub
  apply card_lt_card
  have s : allFull G Q ⊆ allFull G P :=
    fun _ h => mem_allFull.mpr ((mem_allFull.mp h).down ps)
  exact (ssubset_iff_of_subset s).mpr
    ⟨x,hx,fun h => full_not_fixed (mem_allFull.mp h) hi⟩

namespace Compute
variable [LinearOrder V] (G : Graph V) [DecidableRel G.adj]

def visit : ℕ → State V → Bool
  | 0, _ => false
  | k+1, P =>
    let out := branch G P
    out.1 || ((out.2.filter (fun q => visit k q = true)).card != 0)

/-- Number of calls in the full recursion, including the call itself.
The counter uses exactly the finite child set computed by `branch`. -/
def calls : ℕ → State V → ℕ
  | 0, _ => 1
  | k+1, P => 1 + ∑ q ∈ (branch G P).2, calls k q

def solve : Bool := visit G (Fintype.card V + 1) ∅
def nodes : ℕ := calls G (Fintype.card V + 1) ∅

open scoped Classical in
theorem visit_run (k : ℕ) (P : State V) (hk : (allFull G P).card < k) :
    Run G (↑P) (visit G k P) (calls G k P) := by
  induction k generalizing P with
  | zero => omega
  | succ k ih =>
    let a := (branch G P).1
    let D := (branch G P).2
    let C : Finset (Pins V) := D.image (fun q : State V => (↑q : Pins V))
    have st : Step G (↑P) a C := branch_spec G P
    let ans : Pins V → Bool := fun q => visit G k q.toFinset
    let ns : Pins V → ℕ := fun q => calls G k q.toFinset
    have hc (q : Pins V) (h : q ∈ C) : Run G q (ans q) (ns q) := by
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have small := st.fewer_full h
      have h' : (allFull G s).card < k := by omega
      simpa [ans,ns] using ih s h'
    have eqCost : calls G k.succ P = 1 + ∑ q ∈ C, ns q := by
      have inj : Set.InjOn (fun q : State V => (↑q : Pins V)) (↑D) :=
        fun _ _ _ _ he => coe_injective he
      unfold C
      rw [sum_image inj,calls]
      simp [ns,D]
    have same : visit G k.succ P = (a || decide (∃ q ∈ C, ans q = true)) := by
      rw [visit]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,card_ne_zero,
        Finset.Nonempty,mem_filter, C,mem_image]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨q,hq,e⟩
        exact ⟨↑q,⟨q,hq,rfl⟩,by simpa [ans] using e⟩
      · rintro ⟨q,⟨s,hs,rfl⟩,e⟩
        exact ⟨s,hs,by simpa [ans] using e⟩
    rw [same,eqCost]
    exact .node st ans ns hc

theorem solve_run : Run G ∅ (solve G) (nodes G) := by
  have ht := visit_run G (Fintype.card V + 1) ∅
    (Nat.lt_succ_of_le (card_le_univ _))
  simpa only [solve,nodes,Finset.coe_empty] using ht

/-- Correctness of the executable Boolean procedure, also for the empty graph. -/
theorem solve_correct : solve G = true ↔ ∃ f : V → Color, Proper G f := by
  rw [(solve_run G).correct]
  constructor
  · rintro ⟨f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,hf,by simp [Ext]⟩

theorem solve_bound [Nonempty V] :
    nodes G < nodeBound (Fintype.card V) :=
  run_bound (solve_run G)

end Compute
end D2

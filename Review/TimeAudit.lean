import Review.MathlibAudit

/-!
Sharper count for the same search tree. No change to the algorithm,
definition of free sets, or costs assigned to the two kinds of branch.
The key observation is that inserting the newly pinned vertex is disjoint
from the union of the two child families, not just their intersection.
The final estimate concerns node counts. It does not axiomatise RAM time.
-/
namespace Review
open D2 Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : Graph V} {P Q : Pins V}
  {i j : Color} {x : V}

theorem join_bound (hp : Small G P) (hx : Full G P x) (ne : i ≠ j) :
    countF G (put P x i) + countF G (put P x j) ≤ countF G P := by
  let I := smallSets G (put P x i) ∩ smallSets G (put P x j)
  let B := smallSets G (put P x i) ∪ smallSets G (put P x j)
  have inc : I ⊆ B := by
    intro S hs
    exact mem_union.mpr (Or.inl (mem_inter.mp hs).1)
  have nox : ∀ S ∈ B, x ∉ S := by
    intro S h h'
    rcases mem_union.mp h with hi|hj
    · exact full_not_fixed ((mem_small.mp hi).2.full h') (mem_put P x i)
    · exact full_not_fixed ((mem_small.mp hj).2.full h') (mem_put P x j)
  have subB : B ⊆ smallSets G P :=
    union_subset (small_mono (sub_put _ _ _)) (small_mono (sub_put _ _ _))
  have subI : I.image (insert x) ⊆ smallSets G P := by
    intro S hs
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨ht1,ht2⟩ := mem_inter.mp ht
    obtain ⟨s1,f1⟩ := mem_small.mp ht1
    have ins := survives_two hx ne f1 (mem_small.mp ht2).2
    have lim := hp _ ins
    have cs := card_insert_of_notMem (nox T (inc ht))
    exact mem_small.mpr ⟨by omega,ins⟩
  have disj : Disjoint B (I.image (insert x)) := by
    apply disjoint_left.mpr
    intro S hS hI
    obtain ⟨T,_,rfl⟩ := mem_image.mp hI
    exact nox _ hS (mem_insert_self x T)
  have inj : Set.InjOn (insert x : Finset V → Finset V) I := by
    intro S hS T hT h
    simpa [nox _ (inc hS),nox _ (inc hT)] using
      (congrArg (fun Z : Finset V => Z.erase x) h)
  have together := card_le_card (union_subset subB subI)
  rw [card_union_of_disjoint disj, card_image_iff.mpr inj] at together
  unfold countF
  rw [← card_union_add_card_inter]
  exact together

theorem half_small {d : V → Color} (hp : Small G P) (hd : Default G P d)
    (hx : Full G P x) (ne : i ≠ d x) :
    2 * countF G (put P x i) ≤ countF G P := by
  have h := join_bound hp hx ne
  have best := hd x hx i
  omega

def credit (G : Graph V) (P : Pins V) : ℕ := (ranks G P)^26 * (countF G P)^2

/-- A local upper bound for each child, using the sharper count at small nodes. -/
theorem child_credit {a : Bool} {C : Finset (Pins V)} (st : Step G P a C) :
    ∃ b : ℕ, 2 ≤ b ∧ C.card ≤ b ∧ ∀ Q ∈ C, b * credit G Q ≤ credit G P := by
  cases st with
  | big W hw hf =>
    refine ⟨3^16,by decide,batch_size P hw,?_⟩
    intro Q hq
    obtain ⟨c,B,bw,bc,pin⟩ := six_same hq hw
    have ps := batch_sub hq
    have half := ranks_half ps (rank_halves ps (hf.down (Set.Subset.refl _) bw) bc pin)
    have a : 3^16 * (ranks G Q)^26 ≤ (ranks G P)^26 := by
      calc
        _ ≤ 2^26 * (ranks G Q)^26 := Nat.mul_le_mul_right _ (by decide)
        _ = (2 * ranks G Q)^26 := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left half _
    unfold credit
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul a (Nat.pow_le_pow_left (count_mono ps) _)
  | yes => exact ⟨2,le_rfl,by simp,by simp⟩
  | split hp d hd T ht hc _ =>
    refine ⟨4,by decide,alts_size P d hc,?_⟩
    intro Q hq
    obtain ⟨v,hv,k,ne,rfl⟩ := alts_mem hq
    have b := half_small hp hd (mem_allFull.mp (ht hv)) ne
    have f := Nat.pow_le_pow_left b 2
    rw [mul_pow] at f
    unfold credit
    rw [Nat.mul_left_comm 4]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (ranks_down (sub_put P v k)) _) f

variable [Nonempty V]

/-- Compare the child sum to the largest subtree. A nonempty set may
contain just one child, since the upper bound b is still at least two. -/
theorem re_count {a : Bool} {k : ℕ} (r : Run G P a k) : k + 1 ≤ 2 * credit G P := by
  induction r with
  | @node P a C st ans ns _ ih =>
    obtain ⟨b,hb,cb,pay⟩ := child_credit st
    by_cases hn : C.Nonempty
    · obtain ⟨R,hr,large⟩ := exists_max_image C ns hn
      have hsum : ∑ Q ∈ C, ns Q ≤ b * ns R := by
        calc
          _ ≤ ∑ _Q ∈ C, ns R := sum_le_sum (fun q hq => large q hq)
          _ = C.card * ns R := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ cb
      have h1 := Nat.mul_le_mul_left b (ih R hr)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm b 2] at h1
      have h2 := Nat.mul_le_mul_left 2 (pay R hr)
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      have pos : 0 < credit G P :=
        Nat.mul_pos (pow_pos (Nat.mul_pos (Nat.mul_pos rank_pos rank_pos) rank_pos) _)
          (pow_pos count_pos _)
      omega

theorem stronger_tree {a : Bool} {k : ℕ} (r : Run G P a k) :
    k < 2 * ((2 * Fintype.card V)^78 * (Fintype.card V + 1)^30) := by
  have rank3 : ranks G P ≤ (2 * Fintype.card V)^3 := by
    have hr (c : Color) := rank_le (G := G) (P := P) (c := c)
    rw [show (2 * Fintype.card V)^3 = (2 * Fintype.card V) *
      (2 * Fintype.card V) * (2 * Fintype.card V) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hr _) (hr _)) (hr _)
  have b := Nat.mul_le_mul (Nat.pow_le_pow_left rank3 26)
    (Nat.pow_le_pow_left (count_le G P) 2)
  rw [← pow_mul, ← pow_mul] at b
  exact (re_count r).trans (Nat.mul_le_mul_left 2 b)

theorem rechecked_matrix {n : ℕ} (A : D2.Matrix.Adjacency n) (hv : D2.Matrix.Valid A)
    (hn : 0 < n) : D2.Matrix.nodes A < 2 * ((2*n)^78 * (n+1)^30) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin] using stronger_tree (D2.Matrix.bound A hv hn).1

theorem rechecked {W : Type*} {n : ℕ} (H : SimpleGraph W) [DecidableRel H.Adj]
    (e : Fin n ≃ W) (hd : H.diam = 2) :
    (D2.Matrix.decide3 (encode H e) = true ↔ H.Colorable 3) ∧
    D2.Matrix.nodes (encode H e) < 2 * ((2*n)^78 * (n+1)^30) := by
  have hv := (valid_iff_ediam H e).mpr (ediam_two hd).le
  obtain ⟨x,_,_⟩ := SimpleGraph.nontrivial_of_diam_ne_zero (G := H)
    (by rw [hd]; decide)
  exact ⟨(diameter_two_spec H e hd).1,
    rechecked_matrix (encode H e) hv (Nat.zero_lt_of_lt (e.symm x).isLt)⟩

#print axioms Review.join_bound
#print axioms Review.stronger_tree
#print axioms Review.rechecked
#check @Review.rechecked
end
end Review

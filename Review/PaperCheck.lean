import Review.ExactLanguage

/- Additional checks on the interfaces between Algorithm 1 and the formal proof.
   This file belongs to the review only. It does not replace any original proof. -/
namespace PaperCheck
open D2 Finset

/-- The exact-diameter language for raw Boolean matrices, including invalid inputs.
    The path is written in order x,z,y. The strict test needs a missing edge. -/
theorem raw {n : ℕ} (A : Fin n → Fin n → Bool) :
    Review.strict A = true ↔
      (∀ x, A x x = false) ∧ (∀ x y, A x y = A y x) ∧
      (∀ x y, x = y ∨ A x y = true ∨ ∃ z, A x z = true ∧ A z y = true) ∧
      (∃ x y, x ≠ y ∧ A x y = false) ∧
      (∃ f : Fin n → Fin 3, ∀ x y, A x y = true → f x ≠ f y) := by
  rw [Review.strict, Bool.and_eq_true, Review.hasGap, decide_eq_true_eq, Matrix.decide3_iff]
  constructor
  · rintro ⟨gap,⟨loop,symm,h⟩,col⟩
    refine ⟨loop,symm,?_,gap,col⟩
    intro x y
    by_cases e : x = y
    · exact Or.inl e
    rcases h x y e with a | ⟨z,b,c⟩
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨z,(symm x z).trans b,c⟩)
  · rintro ⟨loop,symm,h,gap,col⟩
    refine ⟨gap,⟨loop,symm,?_⟩,col⟩
    intro x y ne
    rcases (h x y).resolve_left ne with a | ⟨z,b,c⟩
    · exact Or.inl a
    · exact Or.inr ⟨z,(symm z x).trans b,c⟩

variable {V : Type} {G : D2.Graph V} {P : Pins V} {d : V → Color} {S : Finset V}

/-- The precheck on line 1 is safe even when a large free set exists. -/
theorem reject_empty (x : V) (h : ∀ i, ¬dom G P x i) : ¬Sol G P := by
  rintro ⟨f,hf,he⟩
  exact h (f x) ((he.put_of x).to_L hf)

/-- The default trial returns this very witness, with all pins respected. -/
theorem certificate [Fintype V] {f : V → Color} (h : TrialOn G P d (allFull G P) f) :
    Proper G f ∧ Ext P f := by
  have ha (x : V) : active G P (allFull G P) x := by
    by_cases hx : Full G P x
    · exact Or.inr (mem_allFull.mpr hx)
    · exact Or.inl hx
  refine ⟨fun x y => h.2.2 (ha x) (ha y),?_⟩
  intro x i pin
  obtain ⟨_,sub,cl⟩ := (h.1 x (fun full => full_not_fixed full pin)).1
  exact cl.single (sub (mem_put _ _ _)) (sub (sub_put _ _ _ pin))

/-- Every nonempty list in a trial has a two-entry encoding, with repetition.
    As in D2.table, an inactive vertex has the dummy singleton containing d(x). -/
theorem rows (d : V → Color) (hne : ∀ x, ¬Full G P x → ∃ i, dom G P x i) :
    ∃ r : V → Bool → Color, ∀ x i, allow G P d x i ↔ ∃ a, r x a = i := by
  classical
  have row (x : V) : ∃ t : Bool → Color, ∀ i, allow G P d x i ↔ ∃ a, t a = i := by
    by_cases h : Full G P x
    · exact ⟨fun _ => d x,fun i => by simp [allow,h,eq_comm]⟩
    obtain ⟨i,hi⟩ := hne x h
    by_cases two : ∃ j, dom G P x j ∧ i ≠ j
    · obtain ⟨j,hj,ne⟩ := two
      refine ⟨fun b => if b then j else i,fun k => ?_⟩
      constructor
      · intro a
        by_cases ik : i = k
        · exact ⟨false,ik⟩
        by_cases jk : j = k
        · exact ⟨true,jk⟩
        exfalso
        apply h
        intro m
        by_cases mi : m = i
        · exact mi.symm ▸ hi
        by_cases mj : m = j
        · exact mj.symm ▸ hj
        exact (third_color ne ik jk mi mj).symm ▸ (a.2 h)
      · rintro ⟨b,rfl⟩
        cases b
        · exact ⟨fun hh => (h hh).elim,fun _ => hi⟩
        · exact ⟨fun hh => (h hh).elim,fun _ => hj⟩
    · refine ⟨fun _ => i,fun k => ?_⟩
      constructor
      · intro a
        exact ⟨false,Classical.byContradiction fun ne => two ⟨k,a.2 h,ne⟩⟩
      · rintro ⟨_,rfl⟩
        exact ⟨fun hh => (h hh).elim,fun _ => hi⟩
  choose r hr using row
  exact ⟨r,hr⟩

/-- One Boolean variable per vertex. Each forbidden pair is a two-literal clause. -/
def Clauses (G : D2.Graph V) (P : Pins V) (S : Finset V)
    (r : V → Bool → Color) (v : V → Bool) : Prop :=
  ∀ x y, active G P S x → active G P S y → G.adj x y →
    ∀ a b, r x a = r y b → v x ≠ a ∨ v y ≠ b

theorem decode {r : V → Bool → Color} (hr : ∀ x i, allow G P d x i ↔ ∃ a, r x a = i)
    (hs : ∀ x ∈ S, Full G P x) {v : V → Bool} (sat : Clauses G P S r v) :
    TrialOn G P d S (fun x => r x (v x)) := by
  have ok (x) := (hr x (r x (v x))).mpr ⟨v x,rfl⟩
  refine ⟨fun x => (ok x).2,fun x hx => (ok x).1 (hs x hx),?_⟩
  intro x y ax ay e eq
  exact (sat x y ax ay e (v x) (v y) eq).elim (fun h => h rfl) (fun h => h rfl)

theorem trial_sat {r : V → Bool → Color} (hr : ∀ x i, allow G P d x i ↔ ∃ a, r x a = i)
    (hs : ∀ x ∈ S, Full G P x) :
    Trial G P d S ↔ ∃ v, Clauses G P S r v := by
  constructor
  · rintro ⟨f,hf,hd,he⟩
    have entry (x : V) : ∃ a, active G P S x → r x a = f x := by
      by_cases ax : active G P S x
      · have allowed : allow G P d x (f x) :=
          ⟨fun hx => hd x (ax.resolve_left (not_not.mpr hx)),hf x⟩
        obtain ⟨a,ha⟩ := (hr x _).mp allowed
        exact ⟨a,fun _ => ha⟩
      · exact ⟨false,fun h => (ax h).elim⟩
    choose v hv using entry
    refine ⟨v,?_⟩
    intro x y ax ay e a b eq
    by_cases va : v x = a
    · subst a
      right
      intro vb
      subst b
      exact he ax ay e ((hv x ax).symm.trans (eq.trans (hv y ay)))
    · exact Or.inl va
  · rintro ⟨v,hv⟩
    exact ⟨_,decode hr hs hv⟩

variable [Fintype V]

/-- The executable test on small sets is equivalent to testing all defaults. -/
theorem small_tests [LinearOrder V] (G : D2.Graph V) [DecidableRel G.adj]
    (p : Compute.State V) (d : V → Color) :
    Compute.conflicts G p d = ∅ ↔ Compute.test G p d (Compute.fullSet G p) = true := by
  rw [Compute.test_spec G p d _ (Finset.Subset.refl _), Compute.fullSet_spec]
  constructor
  · intro h
    by_contra fail
    obtain ⟨T,sub,size,nt⟩ := small_conflict (fun _ hx => mem_allFull.mp hx) fail
    have mem := (Compute.conflict_spec G p d T).mpr ⟨size,sub,nt⟩
    rw [h] at mem
    exact notMem_empty _ mem
  · rintro ⟨f,hf,hd,he⟩
    apply eq_empty_of_forall_notMem
    intro T hT
    obtain ⟨_,sub,nt⟩ := (Compute.conflict_spec G p d T).mp hT
    exact nt ⟨f,hf,fun x hx => hd x (sub hx),
      fun _ _ ax ay => he (ax.imp_right (@sub _)) (ay.imp_right (@sub _))⟩

/-- A search may stop as soon as one child has actually supplied a colouring.
    For an unsuccessful search every child must have been visited. This permits
    arbitrary visit orders, including full evaluation. -/
def returned (C D : Finset (Pins V)) (results : Pins V → Option (V → Color)) :
    Option (V → Color) → Prop
  | none => D = C ∧ ∀ q ∈ D, results q = none
  | some f => ∃ q ∈ D, results q = some f

inductive Trace (G : D2.Graph V) : Pins V → Option (V → Color) → ℕ → Prop where
  | empty {P : Pins V} (x : V) (bad : ∀ i, ¬dom G P x i) : Trace G P none 1
  | accept {P : Pins V} {d f : V → Color} (sm : Small G P) (hd : Default G P d)
      (ok : TrialOn G P d (allFull G P) f) : Trace G P (some f) 1
  | branch {P : Pins V} {C D : Finset (Pins V)} (st : Step G P false C) (sub : D ⊆ C)
      (results : Pins V → Option (V → Color)) (sizes : Pins V → ℕ)
      (children : ∀ q ∈ D, Trace G q (results q) (sizes q))
      (out : Option (V → Color)) (ret : returned C D results out) :
      Trace G P out (1 + ∑ q ∈ D, sizes q)

variable {out : Option (V → Color)} {k : ℕ}

/-- A full run always admits such a trace, with the same node count.
    The two optimisations (empty-domain rejection and early success) are optional. -/
theorem realize {a : Bool} (r : Run G P a k) : ∃ out, Trace G P out k := by
  classical
  induction r with
  | @node P a C st ans ns runs ih =>
    cases a with
    | true =>
      cases st with
      | yes sm d hd ht =>
        obtain ⟨f,hf⟩ := ht
        simpa only [sum_empty,Nat.add_zero] using
          (show ∃ o, Trace G P o 1 from ⟨_,.accept sm hd hf⟩)
    | false =>
      have pick (q : Pins V) : ∃ o, q ∈ C → Trace G q o (ns q) := by
        by_cases h : q ∈ C
        · obtain ⟨o,t⟩ := ih q h
          exact ⟨o,fun _ => t⟩
        · exact ⟨none,fun u => (h u).elim⟩
      choose o ho using pick
      by_cases fail : ∀ q ∈ C, o q = none
      · exact ⟨_,.branch st (Finset.Subset.refl C) o ns ho none ⟨rfl,fail⟩⟩
      · push Not at fail
        obtain ⟨q,hq,h⟩ := fail
        cases e : o q with
        | none => exact (h e).elim
        | some f => exact ⟨_,.branch st (Finset.Subset.refl C) o ns ho (some f) ⟨q,hq,e⟩⟩

def compliant (G : D2.Graph V) (P : Pins V) : Option (V → Color) → Prop
  | none => ¬Sol G P
  | some f => Proper G f ∧ Ext P f

theorem contains {Q : Pins V} {C : Finset (Pins V)} (st : Step G P false C)
    (hq : Q ∈ C) : P ⊆ Q := by
  cases st with
  | big => exact batch_sub hq
  | split =>
    obtain ⟨x,_,i,_,rfl⟩ := alts_mem hq
    exact sub_put P x i

theorem valid_output (t : Trace G P out k) : compliant G P out := by
  induction t with
  | empty x bad => exact reject_empty x bad
  | accept _ _ ok => exact certificate ok
  | @branch P C D st sub o ns _ a ret ih =>
    cases a with
    | none =>
      obtain ⟨eq,failed⟩ := ret
      intro sol
      obtain ⟨q,hq,sq⟩ := (st.correct.mp sol).resolve_left (by decide)
      have mem : q ∈ D := eq.symm ▸ hq
      have h := ih q mem
      rw [failed q mem] at h
      exact h sq
    | some f =>
      obtain ⟨q,hq,e⟩ := ret
      have h := ih q hq
      rw [e] at h
      change Proper G f ∧ Ext q f at h
      exact ⟨h.1,fun _ _ pin => h.2 (contains st (sub hq) pin)⟩

variable [Nonempty V]

theorem full_leaf (G : D2.Graph V) (P : Pins V) : ∃ a m, Run G P a m ∧ 1 ≤ m := by
  obtain ⟨a,m,r⟩ := run_exists G P
  refine ⟨a,m,r,?_⟩
  cases r
  exact Nat.le_add_right _ _

/-- Complete all skipped subtrees. This only increases the number of nodes. -/
theorem complete (t : Trace G P out k) : ∃ a m, Run G P a m ∧ k ≤ m := by
  classical
  induction t with
  | empty => exact full_leaf _ _
  | accept => exact full_leaf _ _
  | @branch P C D st sub o ns _ _ _ ih =>
    have fill (q : Pins V) : ∃ a m, Run G q a m ∧ (q ∈ D → ns q ≤ m) := by
      by_cases h : q ∈ D
      · obtain ⟨a,m,r,le⟩ := ih q h
        exact ⟨a,m,r,fun _ => le⟩
      · obtain ⟨a,m,r⟩ := run_exists G q
        exact ⟨a,m,r,fun hq => (h hq).elim⟩
    choose a m hm using fill
    have sumle : ∑ q ∈ D, ns q ≤ ∑ q ∈ C, m q :=
      (sum_le_sum (s := D) (f := ns) (g := m) (fun q hq => (hm q).2 hq)).trans
        (sum_le_sum_of_subset sub)
    exact ⟨_,_,.node st a m (fun q _ => (hm q).1),Nat.add_le_add le_rfl sumle⟩

theorem checked (t : Trace G P out k) :
    compliant G P out ∧ k < 2 * ((2 * Fintype.card V)^78 * (Fintype.card V + 1)^30) := by
  obtain ⟨_,_,r,h⟩ := complete t
  exact ⟨valid_output t,lt_of_le_of_lt h (Review.stronger_tree r)⟩

#print axioms realize
#print axioms checked

#print axioms raw
#print axioms reject_empty
#print axioms certificate
#print axioms rows
#print axioms decode
#print axioms trial_sat
#print axioms small_tests
end PaperCheck

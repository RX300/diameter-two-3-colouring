import D2.Count

/-!
The default test is a list-colouring problem with at most two options per
active vertex. The small witness for its failure follows from the majority
operation on binary domains. We prove the needed statement directly.
-/
namespace D2
open Finset
open scoped Classical
noncomputable section
variable {V : Type} (G : Graph V) (P : Pins V) (d : V → Color)

def active (S : Finset V) (x : V) := ¬Full G P x ∨ x ∈ S

def TrialOn (S : Finset V) (f : V → Color) : Prop :=
  (∀ x, ¬Full G P x → dom G P x (f x)) ∧
  (∀ x ∈ S, f x = d x) ∧
  (∀ ⦃x y⦄, active G P S x → active G P S y → G.adj x y → f x ≠ f y)

def Trial (S : Finset V) : Prop := ∃ f, TrialOn G P d S f

variable {G P d} {S T : Finset V}

theorem Ext.trial {f : V → Color} (he : Ext P f) (hf : Proper G f)
    (hd : ∀ x ∈ S, f x = d x) : Trial G P d S :=
  ⟨f,fun x _ => (he.put_of x).to_L hf,hd,fun _ _ _ _ e => hf e⟩

def votes (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

theorem shared_vote {a b c d e f : Prop} (h : votes a b c) (k : votes d e f) :
    (a ∧ d) ∨ (b ∧ e) ∨ (c ∧ f) := by
  unfold votes at *
  rcases h with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rcases k with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> tauto

theorem voted_color {x : V} (nf : ¬Full G P x)
    {i j k : Color} (hi : dom G P x i) (hj : dom G P x j) (hk : dom G P x k) :
    ∃ m, dom G P x m ∧ votes (i = m) (j = m) (k = m) := by
  by_cases e : i = j
  · exact ⟨i,hi,Or.inl ⟨rfl,e.symm⟩⟩
  by_cases f : i = k
  · exact ⟨i,hi,Or.inr (Or.inl ⟨rfl,f.symm⟩)⟩
  by_cases g : j = k
  · exact ⟨j,hj,Or.inr (Or.inr ⟨rfl,g.symm⟩)⟩
  exfalso
  apply nf
  intro r
  by_cases ri : r = i
  · exact ri.symm ▸ hi
  by_cases rj : r = j
  · exact rj.symm ▸ hj
  exact (third_color e f g ri rj).symm ▸ hk

theorem combine_trials (hs : ∀ x ∈ S, Full G P x) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : Trial G P d (S.erase a)) (hb : Trial G P d (S.erase b))
    (hc : Trial G P d (S.erase c)) : Trial G P d S := by
  obtain ⟨f,hf,df,ef⟩ := ha
  obtain ⟨g,hg,dg,eg⟩ := hb
  obtain ⟨h,hh,dh,eh⟩ := hc
  let agrees (x v : V) (r : V → Color) (i : Color) :=
    active G P (S.erase v) x ∧ r x = i
  have ex (x : V) : ∃ i,
      (¬Full G P x → dom G P x i) ∧ (x ∈ S → i = d x) ∧
      (active G P S x → votes (agrees x a f i) (agrees x b g i) (agrees x c h i)) := by
    by_cases hx : Full G P x
    · refine ⟨d x,fun n => (n hx).elim, fun _ => rfl,?_⟩
      intro act
      have m := act.resolve_left (not_not.mpr hx)
      have p (u : V) (r : V → Color) (dr : ∀ v ∈ S.erase u, r v = d v) (ne : x ≠ u) :
          agrees x u r (d x) := by
        have xu := mem_erase.mpr ⟨ne,m⟩
        exact ⟨Or.inr xu,dr x xu⟩
      by_cases xa : x = a
      · exact Or.inr (Or.inr ⟨p b g dg (xa.symm ▸ ab),p c h dh (xa.symm ▸ ac)⟩)
      by_cases xb : x = b
      · exact Or.inr (Or.inl ⟨p a f df xa,p c h dh (xb.symm ▸ bc)⟩)
      exact Or.inl ⟨p a f df xa,p b g dg xb⟩
    · obtain ⟨i,di,vi⟩ := voted_color hx (hf x hx) (hg x hx) (hh x hx)
      refine ⟨i,fun _ => di,fun h => (hx (hs x h)).elim,fun _ => ?_⟩
      have ax (u : V) : active G P (S.erase u) x := Or.inl hx
      simpa only [agrees,ax,true_and] using vi
  choose k hk using ex
  refine ⟨k,fun x => (hk x).1,fun x => (hk x).2.1,?_⟩
  intro x y ax ay e eq
  rcases shared_vote ((hk x).2.2 ax) ((hk y).2.2 ay) with
    ⟨⟨jx,ex⟩,jy,ey⟩|⟨⟨jx,ex⟩,jy,ey⟩|⟨⟨jx,ex⟩,jy,ey⟩
  · exact ef jx jy e (ex.trans (eq.trans ey.symm))
  · exact eg jx jy e (ex.trans (eq.trans ey.symm))
  · exact eh jx jy e (ex.trans (eq.trans ey.symm))

theorem small_conflict (hs : ∀ x ∈ S, Full G P x) (hn : ¬Trial G P d S) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ ¬Trial G P d T := by
  let bad := S.powerset.filter fun T => ¬Trial G P d T
  have hbad : bad.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),hn⟩⟩
  obtain ⟨T,mt,least⟩ := exists_min_image bad Finset.card hbad
  obtain ⟨ht,nt⟩ := mem_filter.mp mt
  have ts := mem_powerset.mp ht
  refine ⟨T,ts,?_,nt⟩
  by_contra! h3
  have ok (x : V) (hx : x ∈ T) : Trial G P d (T.erase x) := by
    by_contra n
    have he := least (T.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x T).trans ts),n⟩)
    rw [card_erase_of_mem hx] at he
    omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h3
  exact nt (combine_trials (fun x h => hs x (ts h)) ab ac bc (ok a ha) (ok b hb) (ok c hc))

variable [Fintype V]

def allFull (G : Graph V) (P : Pins V) : Finset V := univ.filter (Full G P)

@[simp] theorem mem_allFull {x : V} : x ∈ allFull G P ↔ Full G P x := by
  simp [allFull]

theorem all_trial_sol (h : Trial G P d (allFull G P)) : Sol G P := by
  obtain ⟨f,hf,_,ef⟩ := h
  have act (x : V) : active G P (allFull G P) x := by simp [active]; exact (em _).symm
  refine ⟨f,fun x y => ef (act x) (act y),?_⟩
  intro x i hx
  have nf : ¬Full G P x := fun h => full_not_fixed h hx
  obtain ⟨_,s,ha⟩ := (hf x nf).1
  exact ha.single (s (mem_put _ _ _)) (s (sub_put _ _ _ hx))

end
end D2

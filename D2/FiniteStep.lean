import D2.Tree
import D2.FiniteTrial
import Mathlib.Data.Finset.Sort

/-! A deterministic instantiation of Step. The only powerset calls request
a fixed cardinality. Function enumeration is confined to sets of size 16. -/
namespace D2.Compute
open Finset
variable {V : Type} [LinearOrder V]

def pick (S : Finset (Finset V)) (h : S.Nonempty) : Finset V :=
  let L := S.image (fun T => T.sort (· ≤ ·))
  (L.min' (h.image _)).toFinset

theorem pick_mem (S : Finset (Finset V)) (h : S.Nonempty) : pick S h ∈ S := by
  unfold pick
  let L := S.image (fun T => T.sort (· ≤ ·))
  obtain ⟨T,ht,e⟩ := mem_image.mp (min'_mem L (h.image _))
  dsimp
  rw [← e,sort_toFinset]
  exact ht

def putAll (P : State V) (W : Finset V) (f : W → Color) : State V :=
  P ∪ W.attach.image (fun x => (x.val, f x))

theorem putAll_spec (P : State V) (W : Finset V) (f : W → Color) :
    (↑(putAll P W f) : Pins V) = paint P W f := by
  ext ⟨x,i⟩
  simp only [putAll,paint,Finset.mem_coe,Finset.mem_union,mem_image,
    mem_attach,true_and,Set.mem_union,Set.mem_ofPred_eq,Prod.mk.injEq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨y,h⟩,e,hi⟩
    change y = x at e
    subst y
    exact ⟨h,hi⟩
  · rintro ⟨h,hi⟩
    exact ⟨⟨x,h⟩,rfl,hi⟩

def bigChildren (P : State V) (W : Finset V) : Finset (State V) :=
  univ.image (putAll P W)

def otherChildren (P : State V) (d : V → Color) (T : Finset V) : Finset (State V) :=
  (T ×ˢ (univ : Finset Bool)).image fun p => add P p.1 (alt (d p.1) p.2)

open scoped Classical in
theorem big_spec (P : State V) (W : Finset V) :
    (bigChildren P W).image (fun s : State V => (↑s : Pins V)) = batch (↑P) W := by
  unfold bigChildren batch
  rw [image_image]
  ext s
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,putAll_spec]

open scoped Classical in
theorem other_spec (P : State V) (d : V → Color) (T : Finset V) :
    (otherChildren P d T).image (fun s : State V => (↑s : Pins V)) = alts (↑P) d T := by
  unfold otherChildren alts
  rw [image_image]
  apply image_congr
  exact fun _ _ => coe_add _ _ _

def best (m : Color → ℕ) : Color :=
  if m 0 ≥ m 1 ∧ m 0 ≥ m 2 then 0 else if m 1 ≥ m 2 then 1 else 2

theorem best_le (m : Color → ℕ) (i : Color) : m i ≤ m (best m) := by
  unfold best
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
    split_ifs <;> omega

variable [Fintype V] (G : Graph V) [DecidableRel G.adj]

@[noinline] def saveColor (f : V → Color) : State V :=
  (univ : Finset V).image fun x => (x,f x)

def getColor (T : State V) (x : V) : Color :=
  if (x,0) ∈ T then 0 else if (x,1) ∈ T then 1 else 2

@[simp] theorem memoColor_eq (f : V → Color) : getColor (saveColor f) = f := by
  funext x
  have h (i : Color) :
      (x,i) ∈ (univ : Finset V).image (fun y => (y, f y)) ↔ f x = i := by
    simp
  simp only [getColor,saveColor,h]
  generalize f x = c
  fin_cases c <;> decide

def defaultTable (P : State V) : State V :=
  saveColor fun x => if isFull G P x then best (fun i => measure G (add P x i)) else 0

def defaultMap (P : State V) : V → Color := getColor (defaultTable G P)

theorem map_spec (P : State V) : Default G P (defaultMap G P) := by
  intro x hx i
  have h := best_le (fun j => measure G (add P x j)) i
  simpa only [defaultMap,defaultTable,memoColor_eq,isFull_spec,hx,ite_true,measure_spec,coe_add] using h

def wide (P : State V) := (powersetCard 16 (univ : Finset V)).filter
    (fun S => isFree G P S = true)

theorem wide_spec (P : State V) (S : Finset V) :
    S ∈ wide G P ↔ S.card = 16 ∧ Free G P S := by
  simp [wide]

def conflicts (P : State V) (d : V → Color) :=
  (sizeCap V 2).filter (fun S => S ⊆ fullSet G P ∧ test G P d S = false)

theorem conflict_spec (P : State V) (d : V → Color) (S : Finset V) :
    S ∈ conflicts G P d ↔ S.card ≤ 2 ∧ S ⊆ allFull G P ∧ ¬Trial G P d S := by
  simp only [conflicts,mem_filter,sizeCap_spec]
  apply and_congr_right
  intro _
  by_cases h : S ⊆ fullSet G P
  · rw [← test_spec G P d S h,fullSet_spec]
    simp
  · rw [fullSet_spec] at h
    simp [h]

def branch (P : State V) : Bool × Finset (State V) :=
  if h : (wide G P).Nonempty then
    (false, bigChildren P (pick _ h))
  else
    let M := defaultTable G P
    let d := getColor M
    if b : (conflicts G P d).Nonempty then
      (false, otherChildren P d (pick _ b))
    else (true, ∅)

open scoped Classical in
theorem branch_spec (P : State V) :
    Step G (↑P) (branch G P).1 ((branch G P).2.image (fun s : State V => (↑s : Pins V))) := by
  unfold branch
  split
  next h =>
    obtain ⟨hw,hf⟩ := (wide_spec G P _).mp (pick_mem _ h)
    simp only [big_spec]
    exact .big _ hw hf
  next h =>
    have hp : Small G P := by
      intro S hs hc
      exact h ⟨S,(wide_spec G P S).mpr ⟨hc,hs⟩⟩
    dsimp only
    split
    next b =>
      obtain ⟨hs,ht,hn⟩ := (conflict_spec G P _ _).mp (pick_mem _ b)
      simp only [other_spec]
      exact .split hp _ (map_spec G P) _ ht hs hn
    next b =>
      simp only [Finset.image_empty]
      refine .yes hp _ (map_spec G P) ?_
      by_contra nh
      obtain ⟨T,hsub,tc,nt⟩ := small_conflict (fun _ hx => mem_allFull.mp hx) nh
      exact b ⟨T,(conflict_spec G P _ _).mpr ⟨tc,hsub,nt⟩⟩

end D2.Compute

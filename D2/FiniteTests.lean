import D2.Local

/-!
Executable local checks. Every relation produced by an iteration is explicitly
materialized before the next iteration, so the depth of propagation does not
create a recursively expanding term at evaluation time.
-/
namespace D2.Compute
open Finset
abbrev State (V : Type) := Finset (V × Color)
abbrev Entries (V : Type) := Finset ((V × Color) × (V × Color))

/-- Stop an iteration as soon as the table stops changing. -/
def steps {α : Type} [DecidableEq α] (f : α → α) : ℕ → α → α
  | 0, a => a
  | n+1, a => let b := f a; if b = a then b else steps f n b

theorem steps_spec {α : Type} [DecidableEq α] (f : α → α) (k : ℕ) (a : α) :
    steps f k a = f^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [steps,Function.iterate_succ_apply]
    split
    next h =>
      rw [h]
      have loop : ∀ m : ℕ, f^[m] a = a := by
        intro m
        induction m with
        | zero => rfl
        | succ m h1 => rw [Function.iterate_succ_apply,h,h1]
      exact (loop k).symm
    next => exact ih _

@[noinline] def saveBits {α : Type} [Fintype α] (f : α → Bool) : Finset α :=
  univ.filter fun a => f a = true

def getBit {α : Type} [DecidableEq α] (T : Finset α) (a : α) : Bool := decide (a ∈ T)

@[simp] theorem getBit_eq {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool) :
    getBit (saveBits f) = f := by
  funext a
  simp [saveBits,getBit]

variable {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) [DecidableRel G.adj]

def add (A : State V) (v : V) (i : Color) := insert (v,i) A

omit [Fintype V] in
@[simp] theorem coe_add (A : State V) (v : V) (i : Color) :
    (↑(add A v i) : Pins V) = put (↑A) v i := by
  simp [add,put]

def growOnce (A : State V) : State V :=
  A ∪ univ.filter (fun p => ∃ b ∈ A, ∃ d ∈ A, G.adj p.1 b.1 ∧ G.adj p.1 d.1 ∧
    b.2 ≠ d.2 ∧ b.2 ≠ p.2 ∧ d.2 ≠ p.2)

@[simp] theorem growOnce_spec (A : State V) :
    (↑(growOnce G A) : Pins V) = grow G (↑A) := by
  ext p
  simp only [growOnce,grow,mem_coe,Finset.mem_union,mem_filter,mem_univ,
    true_and,Set.mem_union,Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨x,i⟩,hx,⟨y,j⟩,hy,e1,e2,h₁,h₂,h₃⟩
    exact ⟨x,y,i,j,e1,e2,hx,hy,h₁,h₂,h₃⟩
  · rintro ⟨x,y,i,j,e1,e2,hx,hy,h₁,h₂,h₃⟩
    exact ⟨(x,i),hx,(y,j),hy,e1,e2,h₁,h₂,h₃⟩

theorem grow_iters (A : State V) (k : ℕ) :
    (↑((growOnce G)^[k] A) : Pins V) = (grow G)^[k] (↑A) := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',growOnce_spec,ih]

def checkU (P : State V) : Bool :=
  let A := steps (growOnce G) (3*Fintype.card V) P
  decide (∀ x i j, (x,i) ∈ A → (x,j) ∈ A → i = j) &&
  decide (∀ x y i, G.adj x y → (x,i) ∈ A → (y,i) ∈ A → False)

@[simp] theorem checkU_spec (P : State V) : checkU G P = true ↔ U G P := by
  unfold checkU
  simp only [steps_spec,Bool.and_eq_true,decide_eq_true_eq,U_iff]
  unfold saturate
  rw [← grow_iters G P]
  rfl

def checkL (P : State V) : Bool :=
  checkU G P && decide (∀ t : V, ∃ i : Color, checkU G (add P t i) = true)

@[simp] theorem checkL_spec (P : State V) : checkL G P = true ↔ L G P := by
  simp [checkL,L]

def isFull (P : State V) (x : V) : Bool :=
  decide (∀ i : Color, checkL G (add P x i) = true)

@[simp] theorem isFull_spec (P : State V) (x : V) : isFull G P x = true ↔ Full G P x := by
  simp [isFull,Full,dom]

def isLoose (P : State V) (x y : V) : Bool :=
  decide (∀ i j : Color, i ≠ j →
    checkL G (add (add P x i) y j) = true ∨ checkL G (add (add P x j) y i) = true)

@[simp] theorem isLoose_spec (P : State V) (x y : V) :
    isLoose G P x y = true ↔ Loose G P x y := by
  simp [isLoose, Loose, pairPass]

def checkSet (full : V → Bool) (loose : V × V → Bool) (S : Finset V) : Bool :=
  decide (∀ x ∈ S, full x = true) &&
   (decide (∀ x ∈ S, ∀ y ∈ S, ¬ G.adj x y) &&
   (decide (∀ x ∈ S, ∀ y ∈ S, x ≠ y → loose (x,y) = true) &&
    decide (∀ r : V, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.adj r x → G.adj r y → G.adj r z →
      x ≠ y → x ≠ z → y ≠ z → False)))

def isFree (P : State V) : Finset V → Bool :=
  checkSet G (isFull G P) (fun p => isLoose G P p.1 p.2)

@[simp] theorem isFree_spec (P : State V) (S : Finset V) :
    isFree G P S = true ↔ Free G P S := by
  simp only [isFree,checkSet,Bool.and_eq_true,decide_eq_true_eq,isFull_spec,isLoose_spec]
  constructor
  · rintro ⟨f,i,l,t⟩
    exact ⟨fun x => f x,fun x y hx => i x hx y,fun x y hx => l x hx y,
      fun r x y z hx hy hz => t r x hx y hy z hz⟩
  · intro h
    exact ⟨fun _ hx => h.full hx,fun _ hx _ hy => h.indep hx hy,
      fun _ hx _ hy => h.loose hx hy,fun _ _ hx _ hy _ hz => h.thin hx hy hz⟩

def fullSet (P : State V) := univ.filter fun x => isFull G P x = true

@[simp] theorem fullSet_spec (P : State V) : fullSet G P = allFull G P := by
  ext
  simp [fullSet]

def sizeCap (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  (Finset.range (k+1)).biUnion fun j => powersetCard j (univ : Finset V)

@[simp] theorem sizeCap_spec (k : ℕ) (S : Finset V) : S ∈ sizeCap V k ↔ S.card ≤ k := by
  simp [sizeCap,Nat.lt_succ_iff]

def measure (P : State V) : ℕ :=
  let cache := saveBits (isFull G P)
  let full := getBit cache
  let cachePairs := saveBits fun q : V × V =>
    if q.1 = q.2 ∨ G.adj q.1 q.2 ∨ full q.1 = false ∨ full q.2 = false then
      false
    else isLoose G P q.1 q.2
  ((sizeCap V 15).filter fun S => checkSet G full (getBit cachePairs) S = true).card

@[simp] theorem measure_spec (P : State V) : measure G P = countF G P := by
  unfold measure countF
  simp only [getBit_eq]
  congr 1
  ext S
  rw [Finset.mem_filter,sizeCap_spec,mem_small]
  simp only [checkSet, Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨f,i,l,t⟩
    refine ⟨fun x h => (isFull_spec G P x).mp (f x h),fun x y hx => i x hx y,?_,
      fun r x y z hx hy hz => t r x hx y hy z hz⟩
    intro x y hx hy ne
    have a := l x hx y hy ne
    simpa [ne,i x hx y hy,f x hx,f y hy] using a
  · intro h
    have f (x : V) (hx : x ∈ S) : isFull G P x = true :=
      (isFull_spec _ _ _).mpr (h.full hx)
    refine ⟨f,fun _ hx _ hy => h.indep hx hy,?_,
      fun _ _ hx _ hy _ hz => h.thin hx hy hz⟩
    intro x hx y hy ne
    simp only [ne,h.indep hx hy,f x hx,f y hy, Bool.true_eq_false, or_self,ite_false]
    exact (isLoose_spec _ _ _ _).mpr (h.loose hx hy ne)

end D2.Compute

import D2.Geometry

/-!
A signed vertex is read as a bit when it is pinned in the two colours other
than c. The separating assignment may depend on the pair of signed vertices.
The construction never assumes that any local test extends to a full solution.
-/
namespace D2

def alt (c : Color) (b : Bool) : Color := if b then c + 2 else c + 1
theorem alt_ne : ∀ (c : Color) (b : Bool), alt c b ≠ c := by decide
theorem alt_flip : ∀ (c : Color) (b : Bool), alt c b ≠ alt c (!b) := by decide
theorem all_colors : ∀ (c h : Color), h = alt c false ∨ h = alt c true ∨ h = c := by decide

abbrev Marker (V : Type) := V × Bool

variable {V : Type}
def Reads (A : Pins V) (c : Color) (m : Marker V) (b : Bool) :=
  (m.1, alt c (m.2 ^^ b)) ∈ A

def Sep (G : Graph V) (P : Pins V) (c : Color) (m n : Marker V) :=
  ∃ A, Closed G A ∧ P ⊆ A ∧ ∃ b, Reads A c m b ∧ Reads A c n (!b)

def Copies (G : Graph V) (Q : Pins V) (c : Color) (m n : Marker V) :=
  ∀ ⦃A⦄, Closed G A → Q ⊆ A → ∀ ⦃b⦄, Reads A c m b → Reads A c n b

variable {G : Graph V} {P Q A : Pins V} {c : Color} {m n m' n' : Marker V}

theorem Sep.symm (h : Sep G P c m n) : Sep G P c n m := by
  obtain ⟨A,ha,ps,b,hb,hd⟩ := h
  exact ⟨A,ha,ps,!b,hd,by simpa using hb⟩

theorem Sep.ne (h : Sep G P c m n) : m ≠ n := by
  rintro rfl
  obtain ⟨A,ha,_,b,hb,hd⟩ := h
  have he := ha.single hb hd
  have he' : (m.2 ^^ (!b)) = !(m.2 ^^ b) := by cases m.2 <;> cases b <;> decide
  rw [he'] at he
  exact alt_flip _ _ he

theorem Sep.down (h : Sep G Q c m n) (ps : P ⊆ Q) : Sep G P c m n := by
  obtain ⟨A,ha,qs,b,hb,hd⟩ := h
  exact ⟨A,ha,ps.trans qs,b,hb,hd⟩

theorem Sep.copy (h : Sep G Q c m n) (ps : P ⊆ Q) (hm : Copies G Q c m m')
    (hn : Copies G Q c n n') : Sep G P c m' n' := by
  obtain ⟨A,ha,qs,b,hb,hd⟩ := h
  exact ⟨A,ha,ps.trans qs,b,hm ha qs hb,hn ha qs hd⟩

theorem sepSameSign {x y : V} (ha : Closed G A) (ps : P ⊆ A)
    (hx : (x,alt c false) ∈ A) (hy : (y,alt c true) ∈ A) (s : Bool) :
    Sep G P c (x,s) (y,s) := by
  refine ⟨A,ha,ps,s,?_,?_⟩
  · cases s <;> exact hx
  · cases s <;> exact hy

theorem copiesRefl : Copies G Q c m m := fun _ _ _ _ h => h

variable {t u v a d b e : V}

theorem forceFlip (ha : Closed G A) {i : Bool} (at' : G.adj a t) (au : G.adj a u)
    (ht : (t,alt c i) ∈ A) (hu : (u,c) ∈ A) :
    (a,alt c (!i)) ∈ A :=
  ha.force at' au ht hu (alt_ne c i) (alt_flip c i) (alt_ne c (!i)).symm

theorem Link.copies (h : Link G t u v a d) (hu : (u,c) ∈ Q)
    (hv : (v,c) ∈ Q) (s : Bool) :
    Copies G Q c (t,s) (a,!s) ∧ Copies G Q c (t,s) (d,s) := by
  constructor
  · intro A ha qs i ht
    have h1 := forceFlip ha h.at₁ h.au ht (qs hu)
    have he : ((!s) ^^ i) = !(s ^^ i) := by cases s <;> cases i <;> decide
    change (a,alt c ((!s) ^^ i)) ∈ A
    rw [he]
    exact h1
  · intro A ha qs i ht
    have h1 := forceFlip ha h.at₁ h.au ht (qs hu)
    have h2 := forceFlip ha h.da h.dv h1 (qs hv)
    simp only [Bool.not_not] at h2
    exact h2

/-- The orientation is chosen so u is assigned q and v is assigned p.
The three cases come from the one additional question in L. -/
theorem splitLinks (l : Link G t u v a d) (r : Link G t v u b e)
    (hu : (u,c) ∈ Q) (hv : (v,c) ∈ Q)
    (hp : pairPass G P u v (alt c true) (alt c false)) (s : Bool) :
    ∃ i j, Copies G Q c (t,s) i ∧ Copies G Q c (t,s) j ∧ Sep G P c i j := by
  obtain ⟨i,A,hs,ha⟩ := hp.2 t
  have ht := hs (mem_put _ _ _)
  have h1 := (sub_put _ _ _).trans hs
  have gv := h1 (mem_put _ _ _)
  have h2 := (sub_put _ _ _).trans h1
  have gu := h2 (mem_put _ _ _)
  have ps := (sub_put _ _ _).trans h2
  obtain ⟨ca,cd⟩ := l.copies hu hv s
  obtain ⟨cb,ce⟩ := r.copies hv hu s
  rcases all_colors c i with h|h|h
  · subst i
    have h3 : (a,c) ∈ A := ha.force l.at₁ l.au ht gu
      (alt_flip c false) (alt_ne _ _) (alt_ne _ _)
    have h4 : (d,alt c true) ∈ A := forceFlip ha l.dv l.da gv h3
    exact ⟨(t,s),(d,s),copiesRefl,cd,sepSameSign ha ps ht h4 s⟩
  · subst i
    have h3 : (b,c) ∈ A := ha.force r.at₁ r.au ht gv
      (alt_flip c true) (alt_ne _ _) (alt_ne _ _)
    have h4 : (e,alt c false) ∈ A := forceFlip ha r.dv r.da gu h3
    exact ⟨(e,s),(t,s),ce,copiesRefl,sepSameSign ha ps h4 ht s⟩
  · subst i
    have h3 : (a,alt c false) ∈ A := forceFlip ha l.au l.at₁ gu ht
    have h4 : (b,alt c true) ∈ A := forceFlip ha r.au r.at₁ gv ht
    exact ⟨(a,!s),(b,!s),ca,cb,sepSameSign ha ps h3 h4 (!s)⟩

/-- Each marker at the child has two separated copies at the parent. -/
theorem doubleMarker {B : Finset V} (h : Free G P B) (hs : 6 ≤ B.card)
    (hp : ∀ x ∈ B, (x,c) ∈ Q) (m : Marker V) :
    ∃ i j, Copies G Q c m i ∧ Copies G Q c m j ∧ Sep G P c i j := by
  obtain ⟨t,s⟩ := m
  obtain ⟨x,hx,y,hy,nxy,a,b,d,e,l,r⟩ := twoLinks h hs t
  rcases h.loose hx hy nxy (alt c true) (alt c false) (alt_flip c true) with h1|h1
  · exact splitLinks l r (hp x hx) (hp y hy) h1 s
  · exact splitLinks r l (hp y hy) (hp x hx) (pp_swap h1) s

end D2

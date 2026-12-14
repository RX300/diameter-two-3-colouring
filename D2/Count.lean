import D2.Insert

/-! Small-set counting potential. In the algorithm one enumerates subsets of
sizes 0 through 15, never the entire power set appearing in the specification. -/
namespace D2
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (G : Graph V)

def smallSets (P : Pins V) :=
  (Finset.univ : Finset (Finset V)).filter fun S => S.card ≤ 15 ∧ Free G P S

def countF (P : Pins V) := (smallSets G P).card

def Small (P : Pins V) := ∀ S : Finset V, Free G P S → S.card ≠ 16

variable {G} {P Q : Pins V} {S : Finset V} {x : V} {i j : Color}

@[simp] theorem mem_small : S ∈ smallSets G P ↔ S.card ≤ 15 ∧ Free G P S := by
  simp [smallSets]

theorem count_pos : 0 < countF G P := by
  apply card_pos.mpr
  exact ⟨∅, mem_small.mpr ⟨by simp,free_empty⟩⟩

theorem small_mono (ps : P ⊆ Q) : smallSets G Q ⊆ smallSets G P := by
  intro T ht
  obtain ⟨hc,hf⟩ := mem_small.mp ht
  exact mem_small.mpr ⟨hc,hf.down ps (Finset.Subset.refl _)⟩

theorem count_mono (ps : P ⊆ Q) : countF G Q ≤ countF G P :=
  card_le_card (small_mono ps)

theorem twice_inter (hp : Small G P) (hx : Full G P x) (ne : i ≠ j) :
    2 * (smallSets G (put P x i) ∩ smallSets G (put P x j)).card ≤ countF G P := by
  let T := smallSets G (put P x i) ∩ smallSets G (put P x j)
  have sub : T ⊆ smallSets G P :=
    fun _ h => small_mono (sub_put P x i) (mem_inter.mp h).1
  have nx : ∀ S ∈ T, x ∉ S := by
    intro A h he
    exact full_not_fixed ((mem_small.mp (mem_inter.mp h).1).2.full he) (mem_put P x i)
  have sub' : T.image (insert x) ⊆ smallSets G P := by
    intro A h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_inter.mp hb
    obtain ⟨size,hfi⟩ := mem_small.mp hi
    have hf := survives_two hx ne hfi (mem_small.mp hj).2
    have not16 := hp _ hf
    have eq := card_insert_of_notMem (nx B hb)
    exact mem_small.mpr ⟨by omega,hf⟩
  have disj : Disjoint T (T.image (insert x)) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,_,eq⟩ := mem_image.mp hb
    exact nx A ha (eq ▸ mem_insert_self x B)
  have inj : Set.InjOn (insert x : Finset V → Finset V) T := by
    intro A ha B hb h
    have he := congrArg (fun S : Finset V => S.erase x) h
    simpa [nx _ ha,nx _ hb] using he
  have h := card_le_card (union_subset sub sub')
  rw [card_union_of_disjoint disj,card_image_iff.mpr inj] at h
  rw [two_mul]
  exact h

theorem two_child_bound (hp : Small G P) (hx : Full G P x) (ne : i ≠ j) :
    2 * (countF G (put P x i) + countF G (put P x j)) ≤ 3 * countF G P := by
  have u := card_le_card (union_subset (small_mono (G := G) (sub_put P x i))
    (small_mono (sub_put P x j)))
  have h := twice_inter hp hx ne
  have k := card_union_add_card_inter (smallSets G (put P x i)) (smallSets G (put P x j))
  unfold countF at *
  omega

def Default (G : Graph V) (P : Pins V) (d : V → Color) :=
  ∀ x, Full G P x → ∀ i : Color, countF G (put P x i) ≤ countF G (put P x (d x))

theorem default_exists (G : Graph V) (P : Pins V) : ∃ d, Default G P d := by
  have best (x : V) : ∃ j : Color, ∀ i : Color,
      countF G (put P x i) ≤ countF G (put P x j) := by
    obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset Color)
      (fun i => countF G (put P x i)) univ_nonempty
    exact ⟨j,fun i => hj i (mem_univ i)⟩
  choose d hd using best
  exact ⟨d,fun x _ => hd x⟩

theorem default_bound {d : V → Color} (hp : Small G P) (hd : Default G P d)
    (hx : Full G P x) (ne : i ≠ d x) :
    4 * countF G (put P x i) ≤ 3 * countF G P := by
  have h := two_child_bound hp hx ne
  have he := hd x hx i
  omega
end
end D2

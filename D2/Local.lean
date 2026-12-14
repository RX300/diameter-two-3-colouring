import D2.Binary

/-! From the semantic trial to the finite table test. Inactive vertices are
given a dummy singleton list and their incident edges are ignored. -/
namespace D2
open Finset
open scoped Classical
noncomputable section
variable {V : Type} (G : Graph V) (P : Pins V) (d : V → Color) (S : Finset V)

def allow (x : V) (i : Color) :=
  (Full G P x → i = d x) ∧ (¬Full G P x → dom G P x i)

def table : Table V :=
  {q | allow G P d q.1.1 q.1.2 ∧ allow G P d q.2.1 q.2.2 ∧
      (active G P S q.1.1 → active G P S q.2.1 → G.adj q.1.1 q.2.1 → q.1.2 ≠ q.2.2)}

theorem table_binary : Binary (table G P d S) := by
  intro x i j k hi hj hk ij ik
  by_cases hx : Full G P x
  · exact (hj.1.1 hx).trans (hk.1.1 hx).symm
  by_contra jk
  apply hx
  intro r
  by_cases ri : r = i
  · exact ri.symm ▸ hi.1.2 hx
  by_cases rj : r = j
  · exact rj.symm ▸ hj.1.2 hx
  exact (third_color ij ik jk ri rj).symm ▸ hk.1.2 hx

variable [Fintype V]

/-- This theorem gives a polynomial procedure for testing any trial in Step.
All queries to dom reduce to U_iff and an extra pass over the vertices. -/
theorem Trial_iff (hs : S ⊆ allFull G P) :
    Trial G P d S ↔ Diags (reduceTable (table G P d S)) := by
  rw [← binary_iff _ (table_binary G P d S)]
  constructor
  · rintro ⟨f,hf,df,ef⟩
    let g := fun x : V => if Full G P x then d x else f x
    have ha (x : V) : allow G P d x (g x) := by
      exact ⟨fun hx => by simp [g,hx],fun hx => by simpa [g,hx] using hf x hx⟩
    have eq (x : V) (ax : active G P S x) : g x = f x := by
      by_cases hx : Full G P x
      · have h := ax.resolve_left (not_not.mpr hx)
        simp [g,hx,df x h]
      · simp [g,hx]
    refine ⟨g,?_⟩
    intro x y _ _
    refine ⟨ha x,ha y,?_⟩
    intro ax ay e
    change g x ≠ g y
    rw [eq x ax,eq y ay]
    exact ef ax ay e
  · rintro ⟨f,h⟩
    have ha (x : V) : allow G P d x (f x) := (h (mem_univ x) (mem_univ x)).1
    exact ⟨f,fun x => (ha x).2,fun x hx => (ha x).1 (mem_allFull.mp (hs hx)),
      fun x y => (h (mem_univ x) (mem_univ y)).2.2⟩

end
end D2

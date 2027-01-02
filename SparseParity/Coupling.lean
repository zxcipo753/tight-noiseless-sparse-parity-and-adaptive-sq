module
public import SparseParity.Survival
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R S A I : Type} [Fintype R]
variable (d : StreamEdge W R) (q : R → ℝ) (h : History W R)

theorem path_add (t : ℕ) (f g : History W R → ℝ) :
    pathEval d q 0 t h (fun l => f l + g l) =
      pathEval d q 0 t h f + pathEval d q 0 t h g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [pathEval,ite_eq_left (Nat.zero_le t),mul_add,sum_add_distrib,ih]

theorem mass_cover (hq : ∀ x, 0 ≤ q x) (t : ℕ) (J : Finset I)
    (E F : History W R → Prop) (B : I → History W R → Prop)
    (cover : ∀ l, E l → F l ∨ ∃ j ∈ J, B j l) :
    massOf d q 0 t h E ≤ massOf d q 0 t h F + ∑ j ∈ J, massOf d q 0 t h (B j) := by
  unfold massOf
  rw [← path_sum,← path_add]
  apply path_mono d q 0 t h hq
  intro l _
  have pos (j) : 0 ≤ (if B j l then (1:ℝ) else 0) := by split <;> norm_num
  have allpos := sum_nonneg (s := J) (fun j _ => pos j)
  by_cases e : E l
  · rw [ite_eq_left e]
    rcases cover l e with ok|⟨j,hj,b⟩
    · rw [ite_eq_left ok]; exact le_add_of_nonneg_right allpos
    · have one := single_le_sum (f := fun j => if B j l then (1:ℝ) else 0)
        (fun j _ => pos j) hj
      rw [ite_eq_left b] at one
      exact le_add_of_nonneg_of_le (by split <;> norm_num) one
  · rw [ite_eq_right e]
    exact add_nonneg (by split <;> norm_num) allpos

theorem mass_split [Fintype I] (t : ℕ) (v : History W R → I) (E : I → History W R → Prop) :
    massOf d q 0 t h (fun l => E (v l) l) =
      ∑ y, massOf d q 0 t h (fun l => v l = y ∧ E y l) := by
  unfold massOf
  rw [← path_sum]
  apply congrArg (pathEval d q 0 t h)
  funext l
  rw [sum_eq_single (v l)]
  · simp
  · intro y _ ne; simp [Ne.symm ne]
  · simp

variable [Inhabited R]
def realized (L : W × W → Policy W R A) (i j : ℕ) (z : W × W × R) (w : W) :=
  L (z.1,w) j (if i ≤ j then z.1 else z.2.1,z.2.1) z.2.2

omit [Fintype R] in
theorem realized_eq (L : W × W → Policy W R A) (i j t : ℕ) (hi : i ≤ t) (hj : j < t)
    (l : History W R) :
    realized L i j (snapshot i j t l) (l t).1 =
      L (pairView i t l) j (pairView i j l) (l (j+1)).2 := by
  by_cases e : i ≤ j
  · simp [realized,snapshot,pairView,hi,hj,hj.le,e]
  · simp [realized,snapshot,pairView,hi,hj,hj.le,e,min_eq_right (not_le.mp e).le]

variable [Fintype W] [Fintype S]
/-- The charge B is for a single record-dependent action at a time.
No endpoint count multiplies the erasure cost. -/
def eraseBudget (P : S → R → ℝ) (H : ℝ) (erase : A → S → Prop) (t : ℕ) (B : ℝ) :=
  ∀ i < t, ∀ j < t, ∀ a : W × W × R → W → A,
    ∑ s, massOf d (P s) 0 t h (fun l => passed d q (P s) H 0 t l ∧
      erase (a (snapshot i j t l) (l t).1) s) ≤ B

def listedHere (P : S → R → ℝ) (H : ℝ) (i t : ℕ) (s : S) (l : History W R) :=
  passed d q (P s) H 0 t l ∧ listed d q (P s) H t i (l i).1 (l t).1

def survivor (P : S → R → ℝ) (H : ℝ) (erase : A → S → Prop) (i t : ℕ)
    (y : W × W) (L : Policy W R A) :=
  ∑ s, massOf d (P s) 0 t h (fun l => pairView i t l = y ∧
    listed d q (P s) H t i y.1 y.2 ∧ kept erase i L s t l)

theorem realized_coupling (P : S → R → ℝ) (hp : ∀ s x, 0 ≤ P s x)
    (H : ℝ) (erase : A → S → Prop) (i t : ℕ) (hi : i < t)
    (L : W × W → Policy W R A) (B : ℝ) (charge : eraseBudget d q h P H erase t B) :
    ∑ s, massOf d (P s) 0 t h (listedHere d q P H i t s) ≤
      (∑ y, survivor d q h P H erase i t y (L y)) + t*B := by
  let F := fun s (y : W × W) l => listed d q (P s) H t i y.1 y.2 ∧ kept erase i (L y) s t l
  let E := fun j s l => passed d q (P s) H 0 t l ∧
      erase (realized L i j (snapshot i j t l) (l t).1) s
  have one (s) := mass_cover d (P s) h (hp s) t (range t) (listedHere d q P H i t s)
    (fun l => F s (pairView i t l) l) (fun j => E j s) (by
      intro l hl
      by_cases k : kept erase i (L (pairView i t l)) s t l
      · exact Or.inl ⟨by simpa [pairView,hi.le] using hl.2,k⟩
      · unfold kept at k
        push Not at k
        obtain ⟨j,hj,del⟩ := k
        exact Or.inr ⟨j,mem_range.mpr hj,hl.1,by rw [realized_eq L i j t hi.le hj]; exact del⟩)
  refine le_trans (sum_le_sum fun s _ => one s) ?_
  rw [sum_add_distrib]
  apply add_le_add
  · simp_rw [mass_split d _ h t (pairView i t) (F _)]
    rw [sum_comm]; exact le_rfl
  · rw [sum_comm]
    simpa using sum_le_sum (s := range t) fun j hj => charge i hi j (mem_range.mp hj) (realized L i j)

end SparseParity

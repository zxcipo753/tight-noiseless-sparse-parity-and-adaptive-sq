module
public import SparseParity.Coupling
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R S A : Type} [Fintype R] [Fintype S] [Inhabited R]
variable (d : StreamEdge W R) (q : R → ℝ) (h : History W R)

def listSize (P : S → R → ℝ) (H : ℝ) (i t : ℕ) (y : W × W) : ℝ :=
  #{s | listed d q (P s) H t i y.1 y.2}

def pairProb (i t : ℕ) (y : W × W) :=
  massOf d q 0 t h (fun l => pairView i t l = y)

omit [Inhabited R] in
theorem restrict_test (t : ℕ) (i : ℕ) (y : W × W) (f : W × W → ℝ) :
    pathEval d q 0 t h (fun l => f (pairView i t l) *
        (if pairView i t l = y then 1 else 0)) = f y * pairProb d q h i t y := by
  unfold pairProb massOf
  rw [← path_scale]
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  split
  next e => rw [e]
  · simp

variable [Fintype W]
theorem single_target [Nonempty A] (D : S → R → ℝ) (erase : A → S → Prop)
    (p : ℕ) (G H : ℝ) (hq : ∀ x, 0 ≤ q x) (hd : ∀ s x, 0 ≤ D s x)
    (hg : 0 ≤ G) (moment : rowMoment q D erase p G) (i t : ℕ) (y : W × W) :
    let P := fun s x => q x * D s x
    ∃ (L : Policy W R A) (z : ℝ), 0 ≤ z ∧ pairProb d q h i t y * z^p ≤ G^t ∧
      survivor d q h P H erase i t y L = pairProb d q h i t y * listSize d q P H i t y * z := by
  intro P
  let B := fun s => listed d q (P s) H t i y.1 y.2
  let b := listSize d q P H i t y
  have card : ∑ s, (if B s then (1:ℝ) else 0) = b := by
    unfold b listSize B
    rw [sum_boole]
  have hb : 0 ≤ b := by unfold b listSize; positivity
  let c := fun s => if B s then b⁻¹ else 0
  have hc (s) : 0 ≤ c s := by unfold c; split <;> positivity
  have tot : ∑ s, c s ≤ 1 := by
    have e (s) : c s = b⁻¹ * (if B s then 1 else 0) := by simp [c]
    simp_rw [e,← mul_sum,card]
    rcases hb.eq_or_lt with e|e
    · simp [← e]
    · rw [inv_mul_cancel₀ e.ne']
  obtain ⟨L,u,hu,law,cost⟩ := auxiliary d q D erase p G hq hd hg moment h i t c hc tot
  refine ⟨L,∑ s, u y s,sum_nonneg fun s _ => hu _ _,?_,?_⟩
  · rw [mul_comm,← restrict_test d q h t i y (fun v => (∑ s, u v s)^p)]
    refine le_trans (path_mono d q 0 t h hq ?_) cost
    intro l _
    exact mul_le_of_le_one_right (pow_nonneg (sum_nonneg fun s _ => hu _ _) _) (by split <;> norm_num)
  · rw [mul_sum]
    apply sum_congr rfl
    intro s _
    have eq := law s (fun v => if v = y then 1 else 0)
    rw [restrict_test d q h t i y (fun v => u v s)] at eq
    change _ = pairProb d q h i t y * b * u y s
    rw [show pairProb d q h i t y * b * u y s = b * (u y s * pairProb d q h i t y) by ring,
      ← eq,← path_scale]
    unfold massOf
    apply congrArg (pathEval d (P s) 0 t h)
    funext l
    change (@ite ℝ (pairView i t l = y ∧ B s ∧ kept erase i L s t l) (Classical.propDecidable _) 1 0) = _
    by_cases bs : B s
    · have bpos : 0 < b := by
        rw [← card]
        exact sum_pos' (fun _ _ => by split <;> norm_num)
          ⟨s,mem_univ _,by rw [ite_eq_left bs]; norm_num⟩
      by_cases k : kept erase i L s t l <;> by_cases a : pairView i t l = y <;>
        simp [k,a,c,bs,bpos.ne']
    · simp [bs,c]

omit [Fintype R] [Inhabited R] in
theorem weighted_power (w z : W → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (n : ℕ) :
    (∑ i, w i * z i)^(n+1) ≤ (∑ i, w i)^n * ∑ i, w i * (z i)^(n+1) := by
  obtain ⟨u,_,eq,le⟩ := fiber_mean w hw (fun i (_ : Unit) => z i) (fun i _ => hz i) (n+1)
  simp only [Fintype.sum_unique] at le
  rw [← eq (),mul_pow,pow_succ (∑ i, w i),mul_assoc]
  exact mul_le_mul_of_nonneg_left le (pow_nonneg (sum_nonneg fun i _ => hw i) n)

end SparseParity

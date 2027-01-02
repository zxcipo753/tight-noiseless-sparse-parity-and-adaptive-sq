module
public import SparseParity.Hypercontractivity
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W X : Type} {n k : ℕ}

def cell [Fintype X] (e : X → W) (p : X → ℝ) (w : W) :=
  ∑ x, if e x = w then p x else 0

theorem cell_pos [Fintype X] (e : X → W) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (w : W) :
    0 ≤ cell e p w := sum_nonneg fun x _ => by split; exact hp _; exact le_rfl

theorem cell_integral [Fintype X] [Fintype W] (e : X → W) (p : X → ℝ) (g : W → ℝ) :
    ∑ w, cell e p w * g w = ∑ x, p x * g (e x) := by
  unfold cell
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem cell_total [Fintype X] [Fintype W] (e : X → W) (p : X → ℝ) :
    ∑ w, cell e p w = ∑ x, p x := by simpa using cell_integral e p (fun _ => 1)

def cellBias (e : Row n → W) (s : Support n k) (w : W) :=
  cell e (trueWeight s) w / cell e fairWeight w - 1

theorem bias_floor (e : Row n → W) (s : Support n k) (w : W) : -1 ≤ cellBias e s w := by
  unfold cellBias
  linarith [div_nonneg (cell_pos e _ (true_nonneg s) w) (cell_pos e _ fair_nonneg w)]

theorem cell_law (e : Row n → W) (s : Support n k) (w : W) :
    cell e fairWeight w * (1+cellBias e s w) = cell e (trueWeight s) w := by
  unfold cellBias
  rw [add_sub_cancel]
  by_cases z : cell e fairWeight w = 0
  · have le : cell e (trueWeight s) w ≤ 2 * cell e fairWeight w := by
      unfold cell
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      split; exact true_le s x; simp
    rw [z,mul_zero] at le
    rw [z,zero_mul]
    exact le_antisymm (cell_pos e _ (true_nonneg s) w) le
  · exact mul_div_cancel₀ _ z

theorem bias_center [Fintype W] (e : Row n → W) (s : Support n k) :
    ∑ w, cell e fairWeight w * cellBias e s w = 0 := by
  have a := sum_congr (s₁ := univ) rfl fun w _ => cell_law e s w
  simp only [mul_add,mul_one,sum_add_distrib,cell_total,fair_total,true_total] at a
  linarith

def score (c : Support n k → ℝ) (a : Row n) :=
  ∑ s, c s * (parityRatio s a - 1)

theorem score_moment (c : Support n k → ℝ) (r : ℕ) (hr : 0 < r) :
    ∑ a, fairWeight a * score c a ^ (2*r) ≤ ((2*r-1)^k * ∑ s, (c s)^2)^r := by
  rw [row_fair]
  refine le_trans (le_of_eq ?_) (hypercontractivity c r hr)
  apply sum_congr rfl
  intro x _
  simp [score,parityRatio,rowRatio,sum_neg_distrib,Even.neg_pow (even_two_mul r)]

theorem cell_score (e : Row n → W) (w : W) (c : Support n k → ℝ) :
    ∑ a, (if e a = w then fairWeight a else 0) * score c a =
      cell e fairWeight w * ∑ s, c s * cellBias e s w := by
  unfold score
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp_rw [mul_left_comm _ (c s),← mul_sum]
  congr 1
  rw [show cell e fairWeight w * cellBias e s w =
      cell e (trueWeight s) w - cell e fairWeight w by linarith [cell_law e s w]]
  unfold cell
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  split <;> simp [trueWeight,mul_sub]

theorem one_cell (e : Row n → W) (w : W) (r : ℕ) (hr : 0 < r) :
    cell e fairWeight w * (∑ s : Support n k, cellBias e s w ^ 2)^r ≤ ((2*r-1)^k:ℝ)^r := by
  let q := fun a => if e a = w then fairWeight a else 0
  let b := fun s : Support n k => cellBias e s w
  let m := cell e fairWeight w
  let z := ∑ s, b s ^ 2
  let K : ℝ := (2*r-1)^k
  have hq (a) : 0 ≤ q a := by unfold q; split; exact fair_nonneg _; exact le_rfl
  have hm : 0 ≤ m := cell_pos _ _ fair_nonneg _
  have hz : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk : 0 ≤ K := pow_nonneg (by linarith) _
  have avg : m*z ≤ ∑ a, q a * |score b a| := by
    have eq : m*z = ∑ a, q a * score b a := by
      simpa only [sq,m,z,b,q] using (cell_score e w b).symm
    rw [eq]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hq a)
  have high : ∑ a, q a * |score b a|^(2*r) ≤ (K*z)^r := by
    refine le_trans ?_ (score_moment b r hr)
    apply sum_le_sum
    intro a _
    rw [(even_two_mul r).pow_abs]
    apply mul_le_mul_of_nonneg_right _ (Even.pow_nonneg (even_two_mul r) _)
    unfold q; split; exact le_rfl; exact fair_nonneg _
  change m * z^r ≤ K^r
  rcases hm.eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  rcases hz.eq_or_lt with g|g
  · rw [← g,zero_pow hr.ne',mul_zero]; positivity
  let l := 2*r-1
  have el : l+1 = 2*r := by unfold l; omega
  have jensen := weighted_power q (fun a => |score b a|) hq (fun _ => abs_nonneg _) l
  rw [el] at jensen
  have key : (m*z)^(2*r) ≤ m^l * (K*z)^r :=
    (pow_le_pow_left₀ (mul_nonneg hm hz) avg _).trans (jensen.trans
      (mul_le_mul_of_nonneg_left high (pow_nonneg hm l)))
  apply le_of_mul_le_mul_left _ (show 0 < m^l * z^r by positivity)
  rw [mul_pow,← el,pow_succ m,el,show 2*r = r+r by omega,pow_add,mul_pow K] at key
  linarith

theorem compression (e : Row n → W) [Fintype W] (r : ℕ) (hr : 0 < r) :
    ∑ w, cell e fairWeight w * (∑ s : Support n k, cellBias e s w ^ 2) ≤
      (2*r-1)^k * (Fintype.card W:ℝ) ^ (1/(r:ℝ)) := by
  have kpos : (0:ℝ) ≤ 2*r-1 := by have : (1:ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
    Real.rpow_one,mul_comm]
  refine le_trans (Real.pow_arith_mean_le_arith_mean_pow univ _ _
    (fun w _ => cell_pos e _ fair_nonneg w) (by rw [cell_total,fair_total])
    (fun w _ => sum_nonneg fun _ _ => sq_nonneg _) r) ?_
  simpa using sum_le_sum (s := univ) fun w _ => one_cell (k := k) e w r hr

end SparseParity

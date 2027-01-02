module
public import SparseParity.BiasMoment
@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace SparseParity

def degreeFactor (d : ℕ) := (d+2) * 256^(d+1) * d^d

theorem dimension_growth (n d h : ℕ) (hp : 0 < h) (hd : d ≤ h) (hu : n ≤ 256*h) :
    dimPoly n (d+1) ≤ degreeFactor d * h * h.choose d := by
  have e : h^d ≤ d^d*h.choose d := by
    by_cases z : d = 0
    · simp [z]
    have b := choose_ratio h d hd
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm] at b
    exact_mod_cast b
  have le (i) (hi : i ∈ range (d+1+1)) : n.choose i ≤ (256*h)^(d+1) := by
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hu _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hi))))
  unfold dimPoly degreeFactor
  refine (sum_le_sum le).trans ?_
  rw [sum_const,smul_eq_mul,card_range,mul_pow,pow_succ h]
  have b := Nat.mul_le_mul_left ((d+2)*256^(d+1)*h) e
  linarith

theorem dimension_linear (n d : ℕ) : n ≤ dimPoly n (d+1) := by
  have e := single_le_sum (s := range (d+1+1)) (f := n.choose) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show 1 < d+1+1 by omega))
  rwa [Nat.choose_one_right] at e

theorem bias_scale (n d h : ℕ) (hp : 0 < h) (hd : d ≤ h) (hl : 128*h ≤ n) (hu : n ≤ 256*h) :
    ((exceptional n (d+1) h).card:ℝ) *
      (2:ℝ)^((dimPoly n (d+1):ℝ)/degreeFactor d) ≤ 2^dimPoly n (d+1) := by
  have c : 0 < degreeFactor d := by
    unfold degreeFactor
    have : 0 < d^d := by cases d <;> simp
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (bias_moment n d h hp hl hu)
  rw [← Real.rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (dimension_growth n d h hp hd hu).trans
    (show degreeFactor d * h * h.choose d ≤ 2*h*h.choose d * degreeFactor d by linarith [Nat.zero_le (degreeFactor d*h*h.choose d)])

/-- Equation (18) with constants 1/256 and 1/degreeFactor (degree-1). -/
theorem polynomial_bias (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (#{f : Coeff n (d+1) | 1 < ((2:ℕ):ℝ)^((n:ℝ)/((256:ℕ):ℝ)) * |polyBias f|}:ℝ) *
        ((2:ℕ):ℝ)^((dimPoly n (d+1):ℝ)/degreeFactor d) ≤ ((2:ℕ):ℝ)^dimPoly n (d+1) := by
  filter_upwards [eventually_ge_atTop (128*(d+1))] with n hn
  simp only [Nat.cast_ofNat]
  let h := n/128
  have hu : n ≤ 256*h := by unfold h; omega
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    (bias_scale n d h (by unfold h; omega) (by unfold h; omega) (by unfold h; omega) hu)
  apply card_le_card
  intro f hf
  refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hf).2
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  rw [← Real.rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : n ≤ h*256)

end SparseParity

module
public import SparseParity.PolyInterval
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity
variable {s h n d M t W : ℕ}

theorem poly_accumulation (hs : 2 ≤ s) (hl : 128*s ≤ h) (ht : t ≤ 2^s) :
    (1+2^(s+1)/(2:ℝ)^h)^t ≤ 2 := by
  let u := 2^(s+1)/(2:ℝ)^h
  have b : (t:ℝ)*u ≤ log 2 := by
    refine le_trans ?_ (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
    unfold u
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (t:ℝ) ≤ 2^s by exact_mod_cast ht) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp u) t).trans ?_
  rw [← exp_nat_mul]
  exact (exp_le_exp.mpr b).trans_eq (exp_log (by norm_num))

theorem poly_factor (hs : 2 ≤ s) (hl : 128*s ≤ h) (ht : t ≤ 2^s)
    (p : ℕ) (hp : 1 ≤ p) (width : W ≤ 2^M) (space : M ≤ s*s*p) :
    intervalFactor (1+2^(s+1)/(2:ℝ)^h) (2^(16*s*p)) W t s * ((2:ℝ)^s)^6 ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n := s+1) (by omega) zero_le_one
  unfold intervalFactor
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
    rpow_one,one_pow,div_mul_eq_mul_div,div_le_one (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (poly_accumulation hs hl ht)
    (pow_le_pow_left₀ (by positivity) (show (W:ℝ) ≤ 2^M by exact_mod_cast width) 2)
    (by positivity) (by norm_num)) (by positivity)) ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_succ',← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_left (s*s) hp]

theorem poly_cost (hs : 2 ≤ s) (hl : 128*s ≤ h) (p E D : ℕ) (hp : 1 ≤ p)
    (he : 1 ≤ E) (count : (E:ℝ)*2^(2*h*p) ≤ 2^D) :
    let H := (2:ℝ)^(16*s*p)
    H*((2:ℝ)^s)^6 ≤ 2^D ∧ 4*H^3*((2^s*E:ℕ):ℝ)*((2:ℝ)^s)^6 ≤ 2^D := by
  intro H
  have a : 2 * h * p ≥ 256*s*p := by nlinarith [Nat.mul_le_mul_right p hl]
  have b := Nat.mul_le_mul_left s hp
  constructor
  · refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ E by exact_mod_cast he)).trans count)
    unfold H
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · unfold H
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ) = 2^2 by norm_num,← pow_mul,
      ← pow_mul,← pow_add,mul_comm ((2:ℝ)^s) (E:ℝ),← mul_assoc,mul_comm _ (E:ℝ),
      mul_assoc,mul_assoc,← pow_add,← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by nlinarith : 2+16*s*p*3+(s+s*6) ≤ 2*h*p)) (by positivity)).trans count

theorem exceptional_nonempty (n d h : ℕ) (hp : 0 < h) : 1 ≤ (exceptional n d h).card := by
  apply card_pos.mpr
  refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa [polyBias,signEval,Mask,Fintype.card_finset] using
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne')

theorem interval_small (T : ℕ) (X N H B : ℝ) (F : ℕ → ℝ)
    (large : 4 ≤ X) (np : 0 < N) (ht : (T:ℝ) ≤ X)
    (low : H*X^6 ≤ N) (del : B*X^6 ≤ N) (mom : ∀ t ≤ T, F t * X^6 ≤ 1) :
    H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) * (N*F (j+1) + ((j+1:ℕ):ℝ)*B) < 2/3*N := by
  have xp : 0 < X := by linarith
  have one (j : ℕ) (hj : j ∈ range T) :
      ((j+1:ℕ):ℝ) * (N*F (j+1) + ((j+1:ℕ):ℝ)*B)*X^6 ≤ 2*X^2*N := by
    have jt : j+1 ≤ T := mem_range.mp hj
    have jx : ((j+1:ℕ):ℝ) ≤ X := (Nat.cast_le.mpr jt).trans ht
    have b : (N*F (j+1) + ((j+1:ℕ):ℝ)*B)*X^6 ≤ 2*X*N := by
      linarith [mul_le_mul_of_nonneg_left (mom _ jt) np.le,
        mul_le_mul_of_nonneg_left del (Nat.cast_nonneg (α := ℝ) (j+1)),
        mul_le_mul_of_nonneg_right jx np.le,mul_le_mul_of_nonneg_right large np.le]
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (j+1)),
      mul_le_mul_of_nonneg_right jx (show 0 ≤ X*N by positivity)]
  have total := sum_le_sum one
  rw [sum_const,card_range,nsmul_eq_mul,← sum_mul] at total
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ X^6 by positivity)
  have e := pow_le_pow_left₀ (by norm_num) large 3
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ X^2*N by positivity),
    mul_le_mul_of_nonneg_right e np.le,mul_le_mul_of_nonneg_right e (show 0 ≤ X^3*N by positivity)]

end SparseParity

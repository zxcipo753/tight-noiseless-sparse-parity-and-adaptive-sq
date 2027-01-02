module
public import SparseParity.Optimum
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity

def bits (N : ℕ) := log N / log ((2:ℕ):ℝ)

theorem choose_upper (n k : ℕ) (hk : 0 < k) (kn : k ≤ n) :
    (n.choose k:ℝ) ≤ (3*n/k:ℝ)^k := by
  have hn := hk.trans_le kn
  let x := (k:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have h : x^k * (n.choose k:ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using single_le_sum
      (f := fun i => x^i * 1^(n-i) * (n.choose i:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le kn))
  have e : (exp x)^n = (exp 1)^k := by
    rw [← exp_nat_mul,← exp_nat_mul]
    unfold x
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hx k)
  rw [← mul_pow,show x * (3*n/k:ℝ) = 3 by unfold x; field_simp]
  exact h.trans ((pow_le_pow_left₀ (by positivity) (add_one_le_exp x) n).trans
    (e.le.trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le k)))

theorem bits_mul (N : ℕ) : bits N * log 2 = log N :=
  div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem bits_width (N M : ℕ) (hN : 0 < N) : bits N ≤ M ↔ N ≤ 2^M := by
  rw [bits,Nat.cast_ofNat,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),← log_pow,
    log_le_log_iff (by positivity) (by positivity)]
  norm_cast

theorem rows_bound (N : ℕ) (hn : 0 < N) (large : 4 ≤ bits N) : (rowCount N:ℝ) ≤ 6*bits N := by
  have h := bits_mul N
  have l : 1/2 < log 2 := by linarith [log_two_gt_d9]
  have b : log N ≤ bits N := by
    nlinarith [log_two_lt_d9]
  have pos : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have e : 0 ≤ log ((N:ℝ)*(log N+2)) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hn) (by linarith))
  have ce := Nat.ceil_lt_add_one (div_nonneg e (by linarith : 0 ≤ log 2))
  rw [log_mul (by positivity) (by positivity)] at ce
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by linarith : 0 < log 2)] at ce
  unfold rowCount
  rw [Nat.cast_add,Nat.cast_ofNat,log_mul (by positivity) (by positivity)]
  have g := log_le_sub_one_of_pos (show 0 < log N+2 by positivity)
  have nn := Nat.cast_nonneg (α := ℝ) ⌈(log (N:ℝ)+log (log N+2))/log 2⌉₊
  nlinarith [log_two_lt_d9]

theorem blocks_bound (N q : ℕ) (hq : 0 < q) (le : q ≤ N) (large : 4 ≤ bits N) :
    (blockCount N q:ℝ)*rowCount N ≤ 12*(bits N)^2*(N/q:ℝ) := by
  have hn := hq.trans_le le
  have pos := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  have u : log N ≤ bits N := by nlinarith [bits_mul N,log_two_lt_d9]
  have a : (blockCount N q:ℝ) ≤ 2*bits N * (N/q:ℝ) := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ (1+log (N:ℝ))*N/q by positivity)).le.trans ?_
    rw [← mul_div_assoc,div_add_one (by positivity),div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [show (q:ℝ) ≤ N by exact_mod_cast le]
  refine (mul_le_mul a (rows_bound N hn large) (by positivity)
    (by have : 0 ≤ bits N := by linarith
        positivity)).trans (le_of_eq ?_)
  ring

end SparseParity

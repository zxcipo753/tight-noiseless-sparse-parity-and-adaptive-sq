module
public import SparseParity.UniformCover
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {n k h m : ℕ}

theorem choose_increasing (hk : h ≤ k) (kn : k ≤ n/2) : n.choose h ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_shrink (mn : m ≤ n) (h : ℕ) :
    m.choose h * n^h ≤ n.choose h * m^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases small : m ≤ h
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < h+1),zero_mul]; exact Nat.zero_le _
    have mul : (m-h)*n ≤ (n-h)*m := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm m n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left h mn) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    rw [mul_right_comm _ _ (h+1),Nat.choose_succ_right_eq,
      mul_right_comm (n.choose _) _ (h+1),Nat.choose_succ_right_eq,pow_succ,pow_succ]
    exact le_trans (le_of_eq (by ring : m.choose h*(m-h)*(n^h*n) = m.choose h*n^h*((m-h)*n)))
      ((Nat.mul_le_mul ih mul).trans_eq (by ring))

def pivotSize (k : ℕ) := max 1 (k/32)

theorem pivot_product_log (hk : 2 ≤ k) (kn : k ≤ n/2)
    (big : 1024 ≤ log (n.choose k)) :
    log ((k.choose (pivotSize k):ℝ) * n.choose (pivotSize k)) ≤ 3/4 * log (n.choose k) := by
  have p : 0 < k := by omega
  have nn : k ≤ n := by omega
  have np : 0 < n := by omega
  let x := (n:ℝ)/k
  have x2 : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast (show 2*k ≤ n by omega))
  have xp : 0 < x := by linarith
  have logx := log_le_log (by norm_num : (0:ℝ) < 2) x2
  have low := log_le_log (pow_pos xp k) (choose_ratio n k nn)
  rw [log_pow] at low
  by_cases e : k < 32
  · rw [show pivotSize k = 1 by unfold pivotSize; omega,Nat.choose_one_right,Nat.choose_one_right]
    have a : (k:ℝ)*n ≤ 2^10*x := by
      unfold x
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      have b : (k:ℝ)^2 ≤ 2^10 := by
        have : (k:ℝ) < 32 := by exact_mod_cast e
        nlinarith
      linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) n)]
    refine (log_le_log (by positivity) a).trans ?_
    rw [log_mul (by positivity) xp.ne',log_pow]
    push_cast
    nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk,log_two_lt_d9,log_two_gt_d9]
  let h := pivotSize k
  have hp : 0 < h := by unfold h pivotSize; omega
  have hk' : h ≤ k := by unfold h pivotSize; omega
  have h1 : 32*(h:ℝ) ≤ k := by exact_mod_cast (show 32*h ≤ k by unfold h pivotSize; omega)
  have h2 : (k:ℝ) ≤ 64*h := by exact_mod_cast (show k ≤ 64*h by unfold h pivotSize; omega)
  have bound : (k.choose h:ℝ) * n.choose h ≤ (2^16*x)^h := by
    refine le_trans (mul_le_mul (choose_upper k h hp hk') (choose_upper n h hp (hk'.trans nn))
      (by positivity) (by positivity)) ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have a : 3*(k:ℝ)/h ≤ 256 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have b : 3*(n:ℝ)/h ≤ 256*x := by
      unfold x
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_mul a b (by positivity) (by positivity)).trans_eq (by ring)
  have hp' : (0:ℝ) < (k.choose h:ℝ)*n.choose h :=
    mul_pos (by exact_mod_cast Nat.choose_pos hk') (by exact_mod_cast Nat.choose_pos (hk'.trans nn))
  refine (log_le_log hp' bound).trans ?_
  rw [log_pow,log_mul (by positivity) xp.ne',log_pow]
  push_cast
  nlinarith [log_two_gt_d9,mul_le_mul_of_nonneg_right h1 (show 0 ≤ log x by
    linarith [log_two_gt_d9]),mul_le_mul_of_nonneg_left logx (Nat.cast_nonneg (α := ℝ) h)]

theorem pivot_tail (mn : m ≤ n) (hk : 2 ≤ k) (kn : k ≤ n/2) :
    ∑ a ∈ range (pivotSize k), (m.choose a:ℝ) ≤
      (k.choose (pivotSize k):ℝ) * n.choose (pivotSize k) := by
  let h := pivotSize k
  have hh : 1 ≤ h := le_max_left _ _
  have h2 : h ≤ k/2 := by unfold h pivotSize; omega
  have l : h ≤ k.choose h :=
    (show h ≤ k by omega).trans ((Nat.choose_one_right k).ge.trans (choose_increasing hh h2))
  have one (a) (ha : a ∈ range h) : (m.choose a:ℝ) ≤ n.choose h := by
    exact_mod_cast (Nat.choose_le_choose a mn).trans
      (choose_increasing (mem_range.mp ha).le (by omega))
  refine le_trans (sum_le_sum one) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)

end SparseParity

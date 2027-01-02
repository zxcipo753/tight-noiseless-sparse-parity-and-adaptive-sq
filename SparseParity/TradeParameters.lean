module
public import SparseParity.PivotScale
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {n k M m T : ℕ}

def scaleRatio (n k M : ℕ) := n * bits (n.choose k) / M
def orderIndex (N M : ℕ) := ⌈128*M/bits N⌉₊
def cutoff (N : ℕ) := exp (log N/32)

theorem order_range (N M : ℕ) (large : 4 ≤ bits N) (lo : bits N ≤ M) :
    128*(M:ℝ) ≤ (orderIndex N M:ℝ)*bits N ∧
      (orderIndex N M:ℝ)*bits N ≤ 129*M ∧ 128 ≤ orderIndex N M := by
  have p : 0 < bits N := by linarith
  have low := (div_le_iff₀ p).mp (Nat.le_ceil (128*M/bits N))
  have high := Nat.ceil_lt_add_one (show 0 ≤ 128*M/bits N by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ p] at high
  unfold orderIndex
  refine ⟨low,by linarith,?_⟩
  exact_mod_cast le_of_mul_le_mul_right (by linarith :
    (128:ℝ)*bits N ≤ (⌈128*M/bits N⌉₊:ℝ)*bits N) p

theorem moment_scale (N M t T : ℕ) (hn : 0 < N) (large : 4 ≤ bits N) (lo : bits N ≤ M)
    (ht : 0 < T) (small : 2048*log T ≤ log N) :
    intervalFactor 1 (cutoff N) (2^M) t (orderIndex N M) * (T:ℝ)^6 ≤ 1 := by
  let m := orderIndex N M
  obtain ⟨low,_,high⟩ := order_range N M large lo
  have h1 : (128:ℝ) ≤ m := by exact_mod_cast high
  have h2 : 128*(M:ℝ)*log 2 ≤ m*log N := by
    rw [← bits_mul N,← mul_assoc (m:ℝ)]
    exact mul_le_mul_of_nonneg_right low (log_pos (by norm_num : (1:ℝ)<2)).le
  have pos : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  unfold intervalFactor cutoff
  rw [one_pow,one_mul,Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) (by norm_num),
    log_one,log_mul (by positivity) (by positivity),log_rpow (by positivity),log_div (by positivity)
    (by positivity),log_pow,log_pow,log_pow,log_exp,log_pow]
  push_cast
  rw [one_div,inv_mul_eq_div,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  change 2*((M:ℝ)*log 2) - m*(log N/32) ≤ (0-6*log T)*((m:ℝ)+1)
  nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) m)]

theorem rare_scale (hk : 2 ≤ k) (kn : k ≤ n/2) (big : 1024 ≤ log (n.choose k))
    (ht : 0 < T) (small : 2048*log T ≤ log (n.choose k)) :
    cutoff (n.choose k)^3 * ((k.choose (pivotSize k):ℝ)*n.choose (pivotSize k)) *
      (T:ℝ)^12 ≤ n.choose k := by
  have a : pivotSize k ≤ k := by unfold pivotSize; omega
  have p := Nat.choose_pos a
  have q := Nat.choose_pos (show pivotSize k ≤ n by omega)
  have b := Nat.choose_pos (show k ≤ n by omega)
  unfold cutoff
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_pow]
  push_cast
  linarith [pivot_product_log hk kn big]

theorem incidence_scale (hk : 2 ≤ k) (kn : k ≤ n/2)
    (large : 4 ≤ bits (n.choose k)) (lo : bits (n.choose k) ≤ M)
    (hi : (2:ℝ)^28*M ≤ n*bits (n.choose k)) (ht : 0 < T)
    (small : 2048*log T ≤ k*log (scaleRatio n k M)) :
    let h := pivotSize k
    let m := orderIndex (n.choose k) M
    m ≤ n ∧ ((n-h).choose (k-h):ℝ)*m.choose h * (T:ℝ)^6 ≤ n.choose k := by
  intro h m
  let L := bits (n.choose k)
  let F := scaleRatio n k M
  have pos : 0 < L := by unfold L; linarith
  have pm : (0:ℝ) < M := by linarith
  have np : 0 < n := by omega
  have hp : 0 < h := by unfold h pivotSize; omega
  have hk' : h ≤ k := by unfold h pivotSize; omega
  have le : (k:ℝ) ≤ 64*h := by exact_mod_cast (show k ≤ 64*h by unfold h pivotSize; omega)
  have f : 2^28 ≤ F := (le_div_iff₀ pm).mpr hi
  have fp : 0 < F := by linarith
  have l := log_le_log (by norm_num : (0:ℝ) < 2^28) f
  rw [log_pow] at l
  push_cast at l
  have lf : 0 ≤ log F := by linarith [log_two_gt_d9]
  have u : (m:ℝ)*L ≤ 129*M := (order_range _ _ large lo).2.1
  have mn : m ≤ n := by
    exact_mod_cast le_of_mul_le_mul_right
      (show (m:ℝ)*L ≤ n*L by linarith [show 2^28*(M:ℝ) ≤ n*L from hi]) pos
  refine ⟨mn,?_⟩
  have decay : ((2:ℝ)^15/F)^h * (T:ℝ)^6 ≤ 1 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_one,
      log_mul (by positivity) (by positivity),log_pow,log_div (by positivity) fp.ne',log_pow,log_pow]
    push_cast
    change 2048*log T ≤ k*log F at small
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_right le lf, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) lf]
  have bound : (k.choose h:ℝ) ≤ 192^h :=
    (choose_upper k h hp hk').trans (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) _)
  have ratio : (192:ℝ)*m/n ≤ 2^15/F := by
    rw [div_le_div_iff₀ (by positivity) fp]
    change _ * ((n:ℝ)*L/M) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ pm]
    linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg pm.le (Nat.cast_nonneg (α := ℝ) n)]
  have shrink : (m.choose h:ℝ) ≤ n.choose h * ((m:ℝ)/n)^h := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast choose_shrink mn h
  have count : ((n-h).choose (k-h):ℝ)*n.choose h = (n.choose k:ℝ)*k.choose h := by
    rw [mul_comm]; exact_mod_cast (incidence n k h hk').symm
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left shrink
    (by positivity : 0 ≤ ((n-h).choose (k-h):ℝ))) (by positivity : 0 ≤ (T:ℝ)^6)) ?_
  rw [← mul_assoc,count,mul_assoc,mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound
    (by positivity : 0 ≤ ((m:ℝ)/n)^h)) (by positivity : 0 ≤ (T:ℝ)^6)) ?_
  rw [← mul_pow,← mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio _) (by positivity)).trans decay

end SparseParity

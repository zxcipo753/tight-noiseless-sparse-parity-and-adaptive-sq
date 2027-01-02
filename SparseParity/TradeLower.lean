module
public import SparseParity.TradeParameters
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {n k M T : ℕ}

theorem cost_scale (hk : 2 ≤ k) (kn : k ≤ n/2) (big : 1024 ≤ log (n.choose k))
    (large : 4 ≤ bits (n.choose k)) (lo : bits (n.choose k) ≤ M)
    (hi : (2:ℝ)^28*M ≤ n*bits (n.choose k)) (ht : 0 < T)
    (small : 2048*log T ≤ log (n.choose k))
    (short : 2048*log T ≤ k*log (scaleRatio n k M)) (t : ℕ) (le : t ≤ T) :
    sparseCost n k (pivotSize k) (orderIndex (n.choose k) M) (cutoff (n.choose k)) t *
      (T:ℝ)^6 ≤ 6*T*n.choose k := by
  let h := pivotSize k
  let m := orderIndex (n.choose k) M
  let H := cutoff (n.choose k)
  let N : ℝ := n.choose k
  let B : ℝ := n.choose h
  let L : ℝ := k.choose h
  let J := ∑ a ∈ range h, (m.choose a:ℝ)
  have np : 0 ≤ N := by unfold N; positivity
  have hp : 0 ≤ H := (exp_pos _).le
  have one : (1:ℝ) ≤ T := by exact_mod_cast ht
  have tle : (t:ℝ) ≤ T := by exact_mod_cast le
  obtain ⟨mn,second⟩ := incidence_scale hk kn large lo hi ht short
  have rare : H^3*(L*B)*(T:ℝ)^12 ≤ N := rare_scale hk kn big ht small
  have tail : J ≤ L*B := pivot_tail mn hk kn
  have jp : 0 ≤ J := sum_nonneg fun _ _ => by positivity
  have first : 4*H^3*J*(T:ℝ)^6 ≤ 4*N := by
    have e := mul_le_mul (mul_le_mul_of_nonneg_left tail (pow_nonneg hp 3))
      (pow_le_pow_right₀ one (by decide : 6 ≤ 12)) (by positivity : 0 ≤ (T:ℝ)^6)
      (mul_nonneg (pow_nonneg hp 3) (jp.trans tail))
    linarith
  have last : √(2*H^3*(N*L)*B)*(T:ℝ)^6 ≤ 2*N := by
    apply le_of_sq_le_sq _ (by positivity)
    have lp : 0 ≤ L := by unfold L; positivity
    have bp : 0 ≤ B := by unfold B; positivity
    rw [mul_pow,sq_sqrt (by positivity),← pow_mul]
    norm_num
    linarith [mul_le_mul_of_nonneg_left rare np,sq_nonneg N]
  change (4*H^3*J + ((n-h).choose (k-h):ℝ)*m.choose h + t/2 * √(2*H^3*(N*L)*B)) *
    (T:ℝ)^6 ≤ 6*T*N
  change ((n-h).choose (k-h):ℝ)*m.choose h*(T:ℝ)^6 ≤ N at second
  linarith [mul_le_mul_of_nonneg_left last (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right one np,mul_le_mul_of_nonneg_right tle np]

theorem count_log (N T M : ℕ) (big : 1024 ≤ log N) (hn : 0 < N)
    (count : 2*N ≤ 3*min (2^T) (2^M)) :
    8 ≤ T ∧ bits N ≤ 2*T := by
  have e : (N:ℝ) ≤ 2^(T+1) := by
    rw [pow_succ]
    have b : 2*N ≤ 3*2^T := count.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact_mod_cast (show N ≤ 2^T*2 by omega)
  have b := log_le_log (by positivity) e
  rw [log_pow,Nat.cast_add,Nat.cast_one] at b
  have hi : 8 ≤ T := by
    have : (8:ℝ) ≤ T := by nlinarith [log_two_lt_d9]
    exact_mod_cast this
  refine ⟨hi,?_⟩
  rw [bits,Nat.cast_ofNat,div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  nlinarith [log_two_gt_d9,show (8:ℝ) ≤ T by exact_mod_cast hi]

theorem many_lower (hk : 2 ≤ k) (kn : k ≤ n/2) (big : 1024 ≤ log (n.choose k))
    (large : 4 ≤ bits (n.choose k)) (lo : bits (n.choose k) ≤ M)
    (hi : (2:ℝ)^28*M ≤ n*bits (n.choose k)) (each : Bool) (ok : feasible n k M T each) :
    min (log (n.choose k)) (k*log (scaleRatio n k M)) ≤ 2048*log T := by
  have nn : k ≤ n := by omega
  have hn := Nat.choose_pos nn
  have hn3 : 3 ≤ n.choose k := by
    have e := choose_increasing (show 1 ≤ k by omega) kn
    rw [Nat.choose_one_right] at e
    omega
  obtain ⟨count,_,_,bound⟩ := feasible_lower (by omega) nn hn3 each ok
  have ht8 := (count_log _ _ _ big hn count).1
  have ht : 0 < T := by omega
  by_contra! short
  obtain ⟨small,less⟩ := lt_min_iff.mp short
  let N : ℝ := n.choose k
  let H := cutoff (n.choose k)
  let m := orderIndex (n.choose k) M
  let F := fun j => intervalFactor 1 H (2^M) j m
  let C := sparseCost n k (pivotSize k) m H
  have np : 0 < N := by unfold N; positivity
  have hp : 1 ≤ H := one_le_exp_iff.mpr (by linarith)
  have t8 : (8:ℝ) ≤ T := by exact_mod_cast ht8
  have one : (1:ℝ) ≤ T := by linarith
  have avg := bound (pivotSize k) m (by unfold pivotSize; omega) H hp
  have hs : H * (T:ℝ)^6 ≤ N := by
    unfold H cutoff N
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_pow]
    push_cast
    linarith
  have localBound (j : ℕ) (hj : j ∈ range T) :
      ((j+1:ℕ):ℝ) * (N*F (j+1)+((j+1:ℕ):ℝ)*C (j+1))*(T:ℝ)^6 ≤
      7*(T:ℝ)^3*N := by
    have le : j+1 ≤ T := mem_range.mp hj
    have a : F (j+1)*(T:ℝ)^6 ≤ 1 := moment_scale _ _ _ _ hn large lo ht small.le
    have b : C (j+1)*(T:ℝ)^6 ≤ 6*T*N := cost_scale hk kn big large lo hi ht small.le less.le _ le
    have jt : ((j+1:ℕ):ℝ) ≤ T := by exact_mod_cast le
    have c : (N*F (j+1)+((j+1:ℕ):ℝ)*C (j+1))*(T:ℝ)^6 ≤ 7*(T:ℝ)^2*N := by
      linarith [mul_le_mul_of_nonneg_left a np.le,
        mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (j+1)),
        mul_le_mul_of_nonneg_right jt (show 0 ≤ (T:ℝ)*N by positivity),
        mul_le_mul_of_nonneg_right (one_le_pow₀ one (n := 2)) np.le]
    rw [mul_assoc]
    exact (mul_le_mul jt c (by
      unfold F C sparseCost intervalFactor
      positivity) (by positivity)).trans_eq (by ring)
  have total := sum_le_sum localBound
  rw [sum_const,card_range,nsmul_eq_mul,← sum_mul] at total
  have all : 2/3*N*(T:ℝ)^6 ≤ 8*(T:ℝ)^4*N := by
    refine le_trans (mul_le_mul_of_nonneg_right avg (by positivity : 0 ≤ (T:ℝ)^6)) ?_
    unfold N H F C at *
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ one (n := 4)) np.le]
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) t8 2)
    (show 0 ≤ (T:ℝ)^4*N by positivity)
  linarith [show 0 < (T:ℝ)^4*N by positivity]

end SparseParity

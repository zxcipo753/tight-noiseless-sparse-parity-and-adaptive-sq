module
public import SparseParity.SmallSparsity
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity
variable {n k M T : ℕ}

theorem full_buffer (hk : 0 < k) (kn : k ≤ n/2) (big : ((1024:ℕ):ℝ) ≤ log n) (each : Bool) :
    ∃ M T : ℕ, feasible n k M T each ∧ (M:ℝ) ≤ ((16:ℕ):ℝ)*n*bits (n.choose k) ∧
      (T:ℝ) ≤ ((6:ℕ):ℝ)*bits (n.choose k) := by
  simp only [Nat.cast_ofNat] at big ⊢
  let N := n.choose k
  let r := rowCount N
  let L := bits N
  have hn : 0 < N := Nat.choose_pos (by omega)
  have l : 4 ≤ L := (dimension_range _ rfl big hk kn).2.1
  have rle : (r:ℝ) ≤ 6*L := rows_bound N hn l
  have acc : 3*1*N ≤ 2^r := by
    have a : 0 < blockCount N N := by
      have := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
      apply Nat.ceil_pos.mpr
      positivity
    exact (Nat.mul_le_mul_right _ (by omega : 3*1 ≤ 8*blockCount N N)).trans
      (row_accuracy _ _ hn hn le_rfl)
  have w : N + 2^(r*(n+1)) ≤ 2^(r*(n+1)+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add_right ((show N ≤ 2^r by omega).trans
      (Nat.pow_le_pow_right (by decide) (by nlinarith))) _
  obtain ⟨width,P,ok⟩ := cover_program n k n 1 r (r*(n+1)+1) (by omega) le_rfl (by simp) w acc
  refine ⟨_,_,deterministic_feasible P (by omega) width ok each,?_,?_⟩
  · push_cast
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    change _ ≤ 16*n*L
    nlinarith [mul_le_mul_of_nonneg_right rle (Nat.cast_nonneg (α := ℝ) n)]
  · simpa only [one_mul] using rle

theorem entropy_dominates (a A : ℝ) (ha : 0 < a) (hp : 0 < A)
    (x : ℝ) (hx : x = log n) (big : 1024 ≤ x) (small : 4*log x ≤ x)
    (size : 8192*A ≤ x) (threshold : 8192*A < a*x)
    (hk : 0 < k) (kn : k ≤ n/2) (low : a*x ≤ k) :
    2048*A*x < log (n.choose k) := by
  have xp : 0 < x := by linarith
  have np : 0 < n := by omega
  have nn : k ≤ n := by omega
  have e := log_le_log (by positivity) (choose_ratio n k nn)
  rw [log_pow] at e
  by_cases poly : (k:ℝ) ≤ x^2
  · have lk := log_le_log (by positivity) poly
    rw [log_pow] at lk; push_cast at lk
    rw [log_div (by positivity) (by positivity),← hx] at e
    nlinarith [mul_le_mul_of_nonneg_left (show log k ≤ x/2 by linarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  · have b : (2:ℝ) ≤ (n:ℝ)/k := (le_div_iff₀ (by positivity)).mpr
      (by exact_mod_cast (show 2*k ≤ n by omega))
    have c := log_le_log (by norm_num : (0:ℝ) < 2) b
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ log ((n:ℝ)/k) by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) k)]

theorem more_space (each : Bool) (ok : feasible n k M T each) :
    feasible n k (M+1) T each := by
  obtain ⟨b,r,W,C,fw,fc,p,P,len,width,rest⟩ := ok
  exact ⟨b,r,W,C,fw,fc,p,P,len,width.trans (Nat.pow_le_pow_right (by decide) (by omega)),rest⟩

/-- Polynomial time forces a constant fraction of n times the bit count
for all sparsities at least a log n, with no assumed space range. -/
theorem polynomial_memory (a A : ℝ) (ha : 0 < a) (hp : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k M T : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (T:ℝ) ≤ (n:ℝ)^A → ∀ each, feasible n k M T each →
      c*n*bits (n.choose k) ≤ M := by
  let D := max ((2:ℝ)^28) (exp (2048*A/a))
  have dp : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ)<2^28) (le_max_left _ _)
  refine ⟨1/(2*D),by positivity,?_⟩
  filter_upwards [eventual_logs (max 1024 (max (8192*A) ((8192*A+2)/a+1))) (1/4) (by norm_num)]
    with n hn
  intro k M T hk kn low budget each ok
  let x := log n
  have big : 1024 ≤ x := (le_max_left _ _).trans hn.1
  have size : 8192*A ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hn.1)
  have bound : (8192*A+2)/a+1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hn.1)
  have threshold : 8192*A < a*x := by
    linarith [(div_lt_iff₀ ha).mp (show (8192*A+2)/a < x by linarith)]
  have dom := entropy_dominates a A ha hp x rfl big (by linarith [show log x ≤ 1/4*x from hn.2.2])
    size threshold hk kn low
  obtain ⟨lg,l,n3⟩ := dimension_range x rfl big hk kn
  have cnt := (feasible_lower hk (by omega) n3 each ok).1
  have ht : 0 < T := lt_of_lt_of_le (by decide : 0 < 8)
    (count_log _ _ _ lg (Nat.choose_pos (by omega)) cnt).1
  have mp : 0 < M := by
    by_contra! z
    rw [show M = 0 by omega,pow_zero] at cnt
    omega
  have need : bits (n.choose k) ≤ ((M+1:ℕ):ℝ) := by
    rw [bits_width _ _ (Nat.choose_pos (by omega)),pow_succ]
    omega
  have time := log_le_log (by positivity) budget
  rw [log_rpow (by exact_mod_cast (show 0 < n by omega))] at time
  let L := bits (n.choose k)
  have main : (n:ℝ)*L ≤ D*((M+1:ℕ):ℝ) := by
    by_cases hi : (2:ℝ)^28*((M+1:ℕ):ℝ) ≤ n*L
    · have k2 : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith [(div_lt_iff₀ ha).mp (show (8192*A+2)/a < log n by exact lt_of_lt_of_le (by linarith) bound)])
      have e := many_lower k2 kn lg l need hi each (more_space each ok)
      have b : (k:ℝ)*log (scaleRatio n k (M+1)) ≤ 2048*A*x := by
        rcases min_le_iff.mp e with e|e
        · unfold x at dom; linarith
        · unfold x; linarith
      have le : log (scaleRatio n k (M+1)) ≤ 2048*A/a := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ)<k by positivity)
        refine b.trans ?_
        rw [← mul_div_assoc,le_div_iff₀ ha]
        unfold x
        linarith [mul_le_mul_of_nonneg_left low hp.le]
      have rat : scaleRatio n k (M+1) ≤ D := by
        apply le_trans _ (le_max_right _ _)
        have p : 0 < scaleRatio n k (M+1) := by
          unfold scaleRatio
          have : 0 < n := by omega
          have : 0 < bits (n.choose k) := by linarith
          positivity
        exact (log_le_log_iff p (exp_pos _)).mp (by rw [log_exp]; exact le)
      exact (div_le_iff₀ (by positivity)).mp rat
    · exact (le_of_not_ge hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [Nat.cast_add,Nat.cast_one] at main
  change (n:ℝ)*L ≤ _
  nlinarith [show (1:ℝ) ≤ M by exact_mod_cast mp]

end SparseParity

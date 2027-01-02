module
public import SparseParity.TradeLower
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {n k M T : ℕ}

def tradeScale (n k M : ℕ) :=
  log (bits (n.choose k)) + min (log (n.choose k)) (k * log (scaleRatio n k M))

theorem single_lower (n M T : ℕ) (lo : bits n ≤ M) (large : 4 ≤ bits n)
    (count : bits n ≤ 2*T) (ht : 8 ≤ T)
    (row : (1:ℝ)/18 * ((n:ℝ)/(2*exp 1*(1+M*log 2))) ≤ T) :
    log (n*bits n/M) ≤ 2048*log T := by
  have hm : (4:ℝ) ≤ M := large.trans lo
  have mp : (0:ℝ) < M := by linarith
  have tp : (8:ℝ) ≤ T := by exact_mod_cast ht
  have lp : 0 < bits n := by linarith
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have b : (1:ℝ)+M*log 2 ≤ 2*M := by nlinarith [log_two_lt_d9]
  have a : (n:ℝ) ≤ 256*T*M := by
    have e : (n:ℝ)/(2*exp 1*(1+M*log 2)) ≤ 18*T := by linarith
    rw [div_le_iff₀ (by positivity)] at e
    have u : exp 1 * (1+M*log 2) ≤ 3*(2*M) :=
      mul_le_mul exp_one_lt_three.le b (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) T),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) T) mp.le]
  have ub : (n:ℝ)*bits n/M ≤ 2^9*(T:ℝ)^2 := by
    rw [div_le_iff₀ mp]
    linarith [mul_le_mul a count lp.le (by positivity)]
  have lt := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ T)
  by_cases z : n = 0
  · simp [z]; linarith
  refine (log_le_log (by positivity) ub).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith

theorem trade_lower (hk : 0 < k) (kn : k ≤ n/2) (big : 1024 ≤ log (n.choose k))
    (large : 4 ≤ bits (n.choose k)) (lo : bits (n.choose k) ≤ M)
    (hi : (2:ℝ)^28*M ≤ n*bits (n.choose k)) (each : Bool) (ok : feasible n k M T each) :
    8 ≤ T ∧ tradeScale n k M ≤ 2050*log T := by
  have nn : k ≤ n := by omega
  have hn := Nat.choose_pos nn
  have hn3 : 3 ≤ n.choose k := by
    by_contra! small
    have e := log_le_log (by positivity : (0:ℝ) < n.choose k)
      (show (n.choose k:ℝ) ≤ 2 by exact_mod_cast (show n.choose k ≤ 2 by omega))
    linarith [log_two_lt_d9]
  obtain ⟨cnt,_,row,_⟩ := feasible_lower hk nn hn3 each ok
  obtain ⟨ht,b⟩ := count_log _ _ _ big hn cnt
  have tp : (2:ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by omega)
  have e : log (bits (n.choose k)) ≤ 2*log T := by
    refine (log_le_log (by linarith) b).trans ?_
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) tp]
  have second : min (log (n.choose k)) (k*log (scaleRatio n k M)) ≤ 2048*log T := by
    by_cases h : 2 ≤ k
    · exact many_lower h kn big large lo hi each ok
    have ek : k = 1 := by omega
    subst k
    apply min_le_of_right_le
    simp only [Nat.choose_one_right,Nat.cast_one,pow_one,scaleRatio,one_mul] at lo large b row ⊢
    exact single_lower n M T lo large b ht row
  exact ⟨ht,by unfold tradeScale; linarith⟩

theorem trade_upper (hk : 0 < k) (kn : k ≤ n) (big : 1024 ≤ log (n.choose k))
    (large : 4 ≤ bits (n.choose k)) (lo : bits (n.choose k) ≤ M)
    (hi : (2:ℝ)^28*M ≤ n*bits (n.choose k)) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
    log (optimum n k M each) ≤ 10*tradeScale n k M := by
  have pm : (0:ℝ) < M := by linarith
  have a : (M:ℝ) ≤ n*bits (n.choose k) := by linarith
  obtain ⟨ok,b⟩ := cover_scale hk kn large lo a each
  let L := bits (n.choose k)
  let F := scaleRatio n k M
  have lp : 4 ≤ L := large
  have f : 2^28 ≤ F := (le_div_iff₀ pm).mpr hi
  have fp : 0 < F := by linarith
  have fl := log_le_log (by norm_num : (0:ℝ) < 2^28) f
  rw [log_pow] at fl
  push_cast at fl
  have bl := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ L by linarith)
  rw [log_pow] at bl
  push_cast at bl
  have pl : 0 ≤ log L := by linarith [log_two_gt_d9]
  have pf : 0 ≤ k*log F := mul_nonneg (by positivity) (by linarith [log_two_gt_d9])
  have logc : log 256 = 8*log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num,log_pow]; norm_num
  refine ⟨ok,?_⟩
  change _ ≤ 10*(log L + min (log (n.choose k)) (k*log F))
  have ne : 0 < L := by linarith
  by_cases z : optimum n k M each = 0
  · rw [z,Nat.cast_zero,log_zero]
    exact mul_nonneg (by norm_num) (add_nonneg pl (le_min (by linarith) pf))
  have p := log_le_log (show (0:ℝ) < optimum n k M each by positivity) b
  rw [show (256*n*bits (n.choose k)/M:ℝ) = 256*F by unfold F scaleRatio; ring] at p
  have hn := Nat.choose_pos kn
  change _ ≤ log (256*L^2*min (n.choose k:ℝ) ((256*F)^k)) at p
  rw [log_mul (by positivity) (lt_min (by positivity) (by positivity)).ne',
    log_mul (by norm_num) (by positivity),log_pow,logc] at p
  push_cast at p
  rcases le_total (log (n.choose k)) (k*log F) with left|right
  · rw [min_eq_left left]
    linarith [log_le_log (lt_min (by positivity) (by positivity)) (min_le_left (n.choose k:ℝ) ((256*F)^k))]
  · rw [min_eq_right right]
    have e := log_le_log (lt_min (by positivity) (by positivity))
      (min_le_right (n.choose k:ℝ) ((256*F)^k))
    rw [log_pow,log_mul (by norm_num) fp.ne',logc] at e
    linarith [mul_le_mul_of_nonneg_left fl (Nat.cast_nonneg (α := ℝ) k)]

/-- Theorem 1. Both sides use natural logs, with the bit count itself
in base two. The explicit threshold is uniform in sparsity and memory. -/
theorem one_pass_tradeoff (sufficient : 2^2048 ≤ n) (hk : 1 ≤ k) (kn : k ≤ n/2)
    (lo : ⌈bits (n.choose k)⌉₊ ≤ M)
    (hi : (M:ℝ) ≤ (n:ℝ)*bits (n.choose k)/2^28) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
    (∀ T, feasible n k M T each → optimum n k M each ≤ T) ∧
    8 ≤ optimum n k M each ∧
    tradeScale n k M / ((2050:ℕ):ℝ) ≤ log (optimum n k M each) ∧
    log (optimum n k M each) ≤ ((10:ℕ):ℝ) * tradeScale n k M := by
  simp only [Nat.cast_ofNat]
  have ge := choose_increasing hk kn
  rw [Nat.choose_one_right] at ge
  have h := log_le_log (by positivity : (0:ℝ) < 2^2048)
    (show (2:ℝ)^2048 ≤ n.choose k by exact_mod_cast sufficient.trans ge)
  rw [log_pow] at h
  push_cast at h
  have big : 1024 ≤ log (n.choose k) := by linarith [log_two_gt_d9]
  have large : 4 ≤ bits (n.choose k) := by
    rw [bits,Nat.cast_ofNat,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    linarith [log_two_lt_d9]
  have a : bits (n.choose k) ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr lo)
  have b : (2:ℝ)^28*M ≤ n*bits (n.choose k) := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hi
  obtain ⟨ok,up⟩ := trade_upper hk (by omega) big large a b each
  obtain ⟨pos,low⟩ := trade_lower hk kn big large a b each ok
  exact ⟨ok,fun _ e => (optimum_spec each e).2,pos,(div_le_iff₀ (by norm_num)).mpr
    (by linarith),up⟩

end SparseParity

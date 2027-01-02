module
public import SparseParity.Threshold
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity

/-- The logarithmic sparsity and proportional memory regime of Corollary 2.
Natural-log constants absorb the change of base. -/
theorem log_sparsity (a C c D : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ k M : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (k:ℝ) ≤ C*log n → c*n*k ≤ M → (M:ℝ) ≤ D*n*k → ∀ each : Bool,
        let y := log (optimum n k M each)
        let x := log n
        (k:ℝ)*log x/((4096:ℕ):ℝ) ≤ y ∧ y ≤ ((60:ℕ):ℝ)*k*log x ∧
        a*x*log x/((4096:ℕ):ℝ) ≤ y ∧ y ≤ ((60:ℕ):ℝ)*C*x*log x ∧
        ∃ b t : ℕ, feasible n k b t each ∧ (b:ℝ) ≤ ((64:ℕ):ℝ)*C*n*x^2 ∧ (t:ℝ) ≤ ((24:ℕ):ℝ)*C*x^2 := by
  let A := max (max 1024 (max C (2/a))) (max (2*log (2*D)) (log (4/c)))
  filter_upwards [eventual_logs A (1/4) (by norm_num)] with n hn
  intro k M hk kn low high w z each y x
  simp only [Nat.cast_ofNat]
  have big : 1024 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hn.1)
  have xp : 0 < x := by linarith
  have small : 4*log x ≤ x := by linarith [show log x ≤ 1/4*x from hn.2.2]
  have xl : 1024 ≤ log x := (le_max_left _ _).trans ((le_max_left _ _).trans hn.2.1)
  have dc : 2*log (2*D) ≤ log x := (le_max_left _ _).trans ((le_max_right _ _).trans hn.2.1)
  have cc : log (4/c) ≤ log x := (le_max_right _ _).trans ((le_max_right _ _).trans hn.2.1)
  have cx : C ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn.1))
  have poly : (k:ℝ) ≤ x^2 := high.trans (by nlinarith)
  obtain ⟨l,u,_⟩ := entropy_range x rfl big small hk kn poly
  obtain ⟨lg,b,_⟩ := dimension_range x rfl big hk kn
  let L := bits (n.choose k)
  let F := scaleRatio n k M
  have lp : 0 < L := by unfold L; linarith
  have np : 0 < n := by omega
  have mp : (0:ℝ) < M := lt_of_lt_of_le (by positivity) w
  have fp : 0 < F := div_pos (mul_pos (by positivity) lp) mp
  have f1 : x/(2*D) ≤ F := by
    unfold F scaleRatio
    rw [div_le_div_iff₀ (by positivity) mp]
    linarith [mul_le_mul_of_nonneg_left z xp.le,
      mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ)*D by positivity)]
  have f2 : F ≤ 4/c*x := by
    unfold F scaleRatio
    rw [div_mul_eq_mul_div,div_le_div_iff₀ mp hc]
    linarith [mul_le_mul_of_nonneg_left w xp.le,
      mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)*c by positivity)]
  have fl := log_le_log (by positivity) f1
  rw [log_div xp.ne' (by positivity)] at fl
  have fu := log_le_log fp f2
  rw [log_mul (by positivity) xp.ne'] at fu
  have lo : L ≤ (M:ℝ) := by
    have x2 : F ≤ n := (log_le_log_iff fp (by positivity)).mp (by change _ ≤ x; linarith)
    have le := (div_le_iff₀ mp).mp x2
    exact le_of_mul_le_mul_left le (by positivity)
  have hi : (2:ℝ)^28*M ≤ n*L := by
    apply (le_div_iff₀ mp).mp
    apply (log_le_log_iff (by positivity) fp).mp
    rw [log_pow]; push_cast; linarith [log_two_lt_d9]
  have kl : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ll : log L ≤ 4*log x := by
    have h : L ≤ 4*x^3 := u.trans (by linarith [mul_le_mul_of_nonneg_right poly xp.le])
    refine (log_le_log lp h).trans ?_
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  obtain ⟨ok,up⟩ := trade_upper hk (by omega) lg b lo hi each
  have ax : 2/a ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn.1))
  have k2 : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith [(div_le_iff₀ ha).mp ax,show a*x ≤ k from low])
  have m := many_lower k2 kn lg b lo hi each ok
  have nlow : (k:ℝ)*log x/2 ≤ log (n.choose k) := by
    have eq : L*log 2 = log (n.choose k) := bits_mul _
    linarith [mul_le_mul_of_nonneg_left (show log x ≤ x/4 by linarith) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le lp.le,show (k:ℝ)*x/2 ≤ L from l,
      mul_pos (show 0 < (k:ℝ) by positivity) xp]
  have ylow : (k:ℝ)*log x/4096 ≤ y := by
    have le : (k:ℝ)*log x/2 ≤ 2048*y := (le_min nlow
      (by change _ ≤ k*log F; linarith [mul_le_mul_of_nonneg_left (show log x/2 ≤ log F by linarith) (Nat.cast_nonneg (α := ℝ) k)])).trans m
    linarith
  have yup : y ≤ 60*k*log x := by
    change y ≤ 10*(log L+min (log (n.choose k)) (k*log F)) at up
    linarith [min_le_right (log (n.choose k)) (k*log F),mul_le_mul_of_nonneg_left
      (show log F ≤ 2*log x by linarith) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right kl (by linarith : 0 ≤ log x)]
  have pl : 0 ≤ log x := by linarith
  refine ⟨ylow,yup,by linarith [mul_le_mul_of_nonneg_right low pl],
    by linarith [mul_le_mul_of_nonneg_right high pl],?_⟩
  obtain ⟨b',t,ok',space,time⟩ := full_buffer hk kn big each
  simp only [Nat.cast_ofNat] at space time
  have cap : bits (n.choose k) ≤ 4*C*x^2 := by linarith [mul_le_mul_of_nonneg_right high xp.le]
  exact ⟨b',t,ok',by linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) n)],
    by linarith⟩

end SparseParity

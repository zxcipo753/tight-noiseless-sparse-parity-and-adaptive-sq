module
public import SparseParity.Tradeoff
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity
variable {n k M T : ℕ}

theorem eventual_logs (A ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A ≤ log n ∧ A ≤ log (log n) ∧ log (log n) ≤ ε*log n := by
  have big : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := big.eventually (isLittleO_log_id_atTop.bound he)
  filter_upwards [big.eventually (eventually_ge_atTop A),
    (tendsto_log_atTop.comp big).eventually (eventually_ge_atTop A),
    big.eventually (eventually_ge_atTop 0),small] with n hn hl p h
  refine ⟨hn,hl,?_⟩
  simp only [id,Real.norm_eq_abs,abs_of_nonneg p] at h
  exact (le_abs_self _).trans h

theorem entropy_range (x : ℝ) (hx : x = log n) (big : 1024 ≤ x)
    (small : 4*log x ≤ x) (hk : 0 < k) (kn : k ≤ n/2) (poly : (k:ℝ) ≤ x^2) :
    (k:ℝ)*x/2 ≤ bits (n.choose k) ∧ bits (n.choose k) ≤ 4*k*x ∧
      x ≤ log (n.choose k) := by
  have nn : k ≤ n := by omega
  have np : 0 < n := by omega
  have xp : 0 < x := by linarith
  have hn := Nat.choose_pos nn
  have low := log_le_log (by positivity) (choose_ratio n k nn)
  have high := log_le_log (by positivity) (choose_upper n k hk nn)
  rw [log_pow,log_div (by positivity) (by positivity),← hx] at low
  rw [log_pow,log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),← hx] at high
  have cap := log_le_log (by positivity) poly
  rw [log_pow] at cap
  push_cast at cap
  have kl := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have kx := mul_le_mul_of_nonneg_left (by linarith : log k ≤ x/2) (Nat.cast_nonneg (α := ℝ) k)
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have q := choose_increasing hk kn
  rw [Nat.choose_one_right] at q
  refine ⟨(le_div_iff₀ l).mpr ?_,(div_le_iff₀ l).mpr ?_,hx.trans_le
    (log_le_log (by positivity) (by exact_mod_cast q))⟩
  · linarith [mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 1)
      (show 0 ≤ (k:ℝ)*x by positivity)]
  · linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (k:ℝ)*x by positivity),
      mul_le_mul_of_nonneg_left (by linarith : log 3 - log k ≤ x) (Nat.cast_nonneg (α := ℝ) k)]

theorem dimension_range (x : ℝ) (hx : x = log n) (big : 1024 ≤ x)
    (hk : 0 < k) (kn : k ≤ n/2) :
    1024 ≤ log (n.choose k) ∧ 4 ≤ bits (n.choose k) ∧ 3 ≤ n.choose k := by
  have ge := choose_increasing hk kn
  rw [Nat.choose_one_right] at ge
  have np : 0 < n := by omega
  have a : 1024 ≤ log (n.choose k) :=
    (big.trans hx.le).trans (log_le_log (by positivity) (by exact_mod_cast ge))
  refine ⟨a,?_,?_⟩
  · rw [bits,Nat.cast_ofNat,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    linarith [log_two_lt_d9]
  · have b : (3:ℝ) ≤ n := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<n by positivity)]
    exact (show 3 ≤ n by exact_mod_cast b).trans ge

theorem sparse_window (x : ℝ) (hx : x = log n) (big : 1024 ≤ x)
    (small : 4*log x ≤ x) (hk : 0 < k) (kn : k ≤ n/2) (poly : (k:ℝ) ≤ x^2)
    (pm : 0 < M) (low : 6*log x ≤ log M) (high : (M:ℝ) ≤ n*bits (n.choose k))
    (each : Bool) :
    let y := log (optimum n k M each)
    0 ≤ y ∧ (k:ℝ)*(x-log M-16) ≤ y ∧ y ≤ k*(x-log M+16*log x) := by
  intro y
  obtain ⟨_,ub,_⟩ := entropy_range x hx big small hk kn poly
  obtain ⟨b,l,n3⟩ := dimension_range x hx big hk kn
  let L := bits (n.choose k)
  have lp : 0 < L := by unfold L; linarith
  have xp : 0 < x := by linarith
  have lx : 4 ≤ log x := by
    have e := log_le_log (by norm_num : (0:ℝ)<2^10) (show (2:ℝ)^10 ≤ x by linarith)
    rw [log_pow] at e; push_cast at e; linarith [log_two_gt_d9]
  have ll : log L ≤ 4*log x := by
    have h : L ≤ 4*x^3 := by
      refine ub.trans ?_
      linarith [mul_le_mul_of_nonneg_right poly xp.le]
    refine (log_le_log lp h).trans ?_
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have lo : L ≤ M := (log_le_log_iff lp (by positivity)).mp (by linarith)
  have km : (k:ℝ) ≤ M := by
    refine le_trans poly ((log_le_log_iff (by positivity) (by positivity)).mp ?_)
    rw [log_pow]; push_cast; linarith
  have np : 0 < n := by omega
  obtain ⟨ok,up⟩ := cover_scale hk (by omega) l lo high each
  obtain ⟨cnt,_,row,_⟩ := feasible_lower hk (by omega) n3 each ok
  let t := optimum n k M each
  have t8 : 8 ≤ t := (count_log _ _ _ b (Nat.choose_pos (by omega)) cnt).1
  have tp : 0 < t := by omega
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have l2 := log_pos (by norm_num : (1:ℝ) < 2)
  have lg (c : ℝ) (hc : 0 < c) (le : c ≤ 256) : log c ≤ 8 := by
    have u := log_le_log hc (show c ≤ 2^8 by linarith)
    rw [log_pow] at u; push_cast at u; linarith [log_two_lt_d9]
  refine ⟨log_nonneg (by change (1:ℝ) ≤ t; exact_mod_cast tp),?_,?_⟩
  · have a := log_le_log (by positivity) row
    rw [log_mul (by norm_num) (by positivity),log_div (by norm_num) (by norm_num),log_one,log_pow,
      log_div (by positivity) (by positivity),← hx] at a
    have den : log (2*exp 1*(k+M*log 2)) ≤ 8+log M := by
      have bnd : (k:ℝ)+M*log 2 ≤ 2*M := by nlinarith [log_two_lt_d9]
      have d := mul_le_mul exp_one_lt_three.le bnd (by positivity) (by norm_num)
      refine (log_le_log (by positivity) (show 2*exp 1*(k+M*log 2) ≤ 12*M by linarith)).trans ?_
      rw [log_mul (by norm_num) (by positivity)]
      linarith [lg 12 (by norm_num) (by norm_num)]
    unfold y
    linarith [lg 18 (by norm_num) (by norm_num),mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) k)]
  · have u : (t:ℝ) ≤ 256*L^2*(256*n*L/M)^k :=
      up.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have a := log_le_log (by positivity) u
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
      log_pow,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),← hx] at a
    push_cast at a
    change log t ≤ _
    linarith [lg 256 (by norm_num) le_rfl,
      mul_le_mul_of_nonneg_left (show log 256 + log L ≤ 6*log x by
        linarith [lg 256 (by norm_num) le_rfl]) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ log x)]

end SparseParity

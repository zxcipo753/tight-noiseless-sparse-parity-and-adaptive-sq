module
public import SparseParity.Asymptotics
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity

theorem log_floor (x y : ℝ) (hx : 1 ≤ log x) (hy : 0 < y) (lo : 8*log x ≤ log y) :
    0 < ⌊y⌋₊ ∧ 6*log x ≤ log ⌊y⌋₊ ∧ log y - 1 ≤ log ⌊y⌋₊ ∧ log ⌊y⌋₊ ≤ log y := by
  have b : 2 ≤ y := by linarith [log_le_sub_one_of_pos hy]
  have f : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  have e := log_le_log hy (show y ≤ 2*⌊y⌋₊ by linarith [Nat.lt_floor_add_one y])
  rw [log_mul (by norm_num) (by positivity)] at e
  exact ⟨f,by linarith [log_two_lt_d9],by linarith [log_two_lt_d9],
    log_le_log (by positivity) (Nat.floor_le hy.le)⟩

/-- Uniform epsilon form of both conclusions of Corollary 3. -/
theorem small_sparsities (C δ ε : ℝ) (hc : 0 < C) (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ C * bits n → ∀ each : Bool,
      let a := ⌊(n:ℝ)*k/bits n⌋₊
      let b := ⌊(n:ℝ)^(1-δ)⌋₊
      |log (optimum n k a each)| ≤ ε*k*log n ∧
      |log (optimum n k b each) - δ*k*log n| ≤ ε*k*log n := by
  let u := min (1/32:ℝ) (min (ε/32) ((1-δ)/8))
  have pu : 0 < u := by unfold u; apply lt_min (by norm_num); apply lt_min <;> linarith
  filter_upwards [eventual_logs (max 1024 (2*C)) u pu] with n hn
  intro k hk hC each a b
  let x := log n
  have np : 0 < n := by
    by_contra! e
    have z := (le_max_left _ _).trans hn.1
    norm_num [Nat.eq_zero_of_le_zero e] at z
  have xp : 1024 ≤ x := (le_max_left _ _).trans hn.1
  have lx : 1 ≤ log x := by linarith [show 1024 ≤ log x from (le_max_left _ _).trans hn.2.1]
  have small : 32*log x ≤ x := by
    linarith [show log x ≤ u*x from hn.2.2,mul_le_mul_of_nonneg_right
      (show u ≤ 1/32 from min_le_left _ _) (show 0 ≤ x by linarith)]
  have err : 32*log x ≤ ε*x := by
    linarith [show log x ≤ u*x from hn.2.2,mul_le_mul_of_nonneg_right
      (show u ≤ ε/32 from (min_le_right _ _).trans (min_le_left _ _)) (show 0 ≤ x by linarith)]
  have margin : 8*log x ≤ (1-δ)*x := by
    linarith [show log x ≤ u*x from hn.2.2,mul_le_mul_of_nonneg_right
      (show u ≤ (1-δ)/8 from (min_le_right _ _).trans (min_le_right _ _)) (show 0 ≤ x by linarith)]
  have px : 0 < x := by linarith
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have bn : 1 ≤ bits n := (le_div_iff₀ l).mpr (by change _ ≤ x; linarith [log_two_lt_d9])
  have bn' : bits n ≤ 2*x := (div_le_iff₀ l).mpr (by change x ≤ _; nlinarith [log_two_gt_d9])
  have bp : 0 < bits n := by linarith
  have poly : (k:ℝ) ≤ x^2 := hC.trans ((mul_le_mul_of_nonneg_left bn' hc.le).trans
    (by nlinarith [show 2*C ≤ x from (le_max_right _ _).trans hn.1]))
  have s : 4*log x ≤ x := by linarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kn : k ≤ n/2 := by
    have e : 2*x^2 ≤ n := (log_le_log_iff (by positivity) (by positivity)).mp (by
      rw [log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      change _ ≤ x
      linarith [log_two_lt_d9])
    have h : 2*k ≤ n := by exact_mod_cast (show (2:ℝ)*k ≤ n by linarith)
    omega
  have L := (entropy_range x rfl xp s hk kn poly).1
  have Lk : (k:ℝ) ≤ bits (n.choose k) := by nlinarith
  let y := (n:ℝ)*k/bits n
  have yp : 0 < y := by unfold y; positivity
  have ylog : x-2*log x ≤ log y := by
    have e := log_le_log bp bn'
    rw [log_mul (by norm_num) px.ne'] at e
    unfold y
    rw [log_div (by positivity) bp.ne',log_mul (by positivity) (by positivity)]
    change x - _ ≤ x + _ - _
    linarith [log_nonneg k1,log_two_lt_d9]
  obtain ⟨ap,al,lower,_⟩ := log_floor x y lx yp (by linarith)
  have ah : (a:ℝ) ≤ n*bits (n.choose k) := by
    refine (Nat.floor_le yp.le).trans ((div_le_self (by positivity) bn).trans ?_)
    exact mul_le_mul_of_nonneg_left Lk (by positivity)
  obtain ⟨pa,_,ua⟩ := sparse_window x rfl xp s hk kn poly ap al ah each
  let z := (n:ℝ)^(1-δ)
  have zp : 0 < z := by unfold z; positivity
  have ze : log z = (1-δ)*x := log_rpow (by positivity) _
  obtain ⟨pb,bl,lower',upper'⟩ := log_floor x z lx zp (by linarith)
  have bh : (b:ℝ) ≤ n*bits (n.choose k) := by
    have e : z ≤ n := (log_le_log_iff zp (by positivity)).mp
      (by change log z ≤ x; nlinarith)
    exact (Nat.floor_le zp.le).trans (e.trans (le_mul_of_one_le_right (by positivity) (k1.trans Lk)))
  obtain ⟨_,lb,ub⟩ := sparse_window x rfl xp s hk kn poly pb bl bh each
  constructor
  · rw [abs_of_nonneg pa]
    refine ua.trans ?_
    rw [mul_comm ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by change x - log ⌊y⌋₊ + _ ≤ ε*x; linarith) (by positivity)
  · rw [abs_le]
    change -(ε*k*x) ≤ log (optimum n k ⌊z⌋₊ each) - δ*k*x ∧
      log (optimum n k ⌊z⌋₊ each) - δ*k*x ≤ ε*k*x
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show δ*x - ε*x ≤ x-log ⌊z⌋₊-16 by linarith)
        (Nat.cast_nonneg (α := ℝ) k)]
    · linarith [mul_le_mul_of_nonneg_left (show x-log ⌊z⌋₊+16*log x ≤ δ*x+ε*x by linarith)
        (Nat.cast_nonneg (α := ℝ) k)]

end SparseParity

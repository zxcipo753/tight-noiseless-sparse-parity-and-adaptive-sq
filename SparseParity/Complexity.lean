module
public import SparseParity.Endpoints
@[expose] public section
noncomputable section
open Real Finset
namespace SparseParity

/-- Theorem 4, expressed via natural logarithms with exact change of base. -/
def sqScale (A N : ℝ) :=
  1 + N/A + log (1 + log (min A N) / (log ((2:ℕ):ℝ) + max 0 (log A - log N))) / log ((2:ℕ):ℝ)

theorem log_split (A N : ℝ) (ha : 0 < A) (hn : 0 < N) :
    log A = log (min A N) + max 0 (log A - log N) := by
  rcases le_total A N with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr (log_le_log ha h)),add_zero]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr (log_le_log hn h))]
    ring

theorem scale_lower (A N : ℝ) (ha : 1 ≤ A) (hn : 2 ≤ N) (q : ℕ) (hq : 1 ≤ q)
    (common : 2*N/3 ≤ 1 + q*A)
    (depth : log 64 + log A ≤ (3/2 : ℝ)^q * (log 64 + log A - log (min A N / 2))) :
    sqScale A N ≤ 8*q := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx : 0 < A := by linarith
  have hy : 0 < N := by linarith
  have common' : N/A ≤ 3*q := by
    rw [div_le_iff₀ hx]
    nlinarith
  let u := log (min A N)
  let v := max 0 (log A - log N)
  have d := log_pos (by norm_num : (1:ℝ) < 2)
  have hv : 0 ≤ v := le_max_left _ _
  have hu : 0 ≤ u := log_nonneg (le_min ha (by linarith))
  have eq : log A = u+v := log_split A N hx hy
  have h64 : log 64 = 6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow]; norm_num
  rw [h64,log_div (lt_min hx hy).ne' (by norm_num)] at depth
  change 6*log 2 + log A ≤ (3/2:ℝ)^q * (6*log 2 + log A - (u - log 2)) at depth
  rw [eq] at depth
  have main : 1+u/(log 2+v) ≤ 7*(3/2:ℝ)^q := by
    rw [add_comm, ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith [mul_nonneg (show 0 ≤ (3/2:ℝ)^q by positivity) hv]
  have l := log_le_log (by positivity) main
  rw [log_mul (by norm_num) (by positivity),log_pow] at l
  have k := log_le_log (by norm_num : (0:ℝ) < 7) (by norm_num : (7:ℝ) ≤ 2^3)
  rw [log_pow] at k
  push_cast at k
  have h : log (1+u/(log 2+v))/log 2 ≤ 4*q := by
    rw [div_le_iff₀ d]
    linarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 3/2)
      (by norm_num : (3:ℝ)/2 ≤ 2)) (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_right hq' d.le]
  unfold sqScale
  simp only [Nat.cast_ofNat]
  linarith

def queryBudget (A N : ℝ) : ℕ :=
  ⌊log (log A / max (((40:ℕ):ℝ)*log ((2:ℕ):ℝ)) (log A - log N)) / log (((11:ℕ):ℝ)/((10:ℕ):ℝ))⌋₊ + 1 +
    ⌈N / (A / ((2:ℕ):ℝ)^43)⌉₊

theorem scale_upper (A N : ℝ) (ha : 1 < A) (hn : 2 ≤ N) :
    (queryBudget A N : ℝ) ≤ 2^43 * sqScale A N := by
  have hx : 0 < A := by linarith
  have hy : 0 < N := by linarith
  let u := log (min A N)
  let v := max 0 (log A - log N)
  let z := max (40*log 2) (log A - log N)
  have d := log_pos (by norm_num : (1:ℝ) < 2)
  have hv : 0 ≤ v := le_max_left _ _
  have hu : 0 ≤ u := log_nonneg (le_min ha.le (by linarith))
  have eq : log A = u+v := log_split A N hx hy
  have hd : 40*log 2 ≤ z := le_max_left _ _
  have hz : 0 < z := by linarith
  have vz : v ≤ z := max_le hz.le (le_max_right _ _)
  have h : log A / z ≤ 2 * (1+u/(log 2+v)) := by
    rw [div_le_iff₀ hz]
    have a : u ≤ 2*(u/(log 2+v))*z := by
      have b := mul_le_mul_of_nonneg_left (show log 2+v ≤ 2*z by linarith)
        (show 0 ≤ u/(log 2+v) by positivity)
      rw [div_mul_cancel₀ _ (by positivity : log 2+v ≠ 0)] at b
      linarith
    linarith
  let L := log (1+u/(log 2+v)) / log 2
  have hl : 0 ≤ L := div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) d.le
  have hlog := log_le_log (div_pos (log_pos ha) hz) h
  rw [log_mul (by norm_num) (by positivity)] at hlog
  have eqL : L * log 2 = log (1+u/(log 2+v)) := div_mul_cancel₀ _ d.ne'
  have c := log_pos (by norm_num : (1:ℝ) < 11/10)
  have k := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ (11/10)^8)
  rw [log_pow] at k
  push_cast at k
  have floor : (⌊log (log A / z) / log (11/10)⌋₊ : ℝ) ≤ 8*(1+L) := by
    by_cases pos : 0 ≤ log (log A / z) / log (11/10)
    · apply (Nat.floor_le pos).trans
      rw [div_le_iff₀ c]
      linarith [mul_le_mul_of_nonneg_left k hl]
    · rw [Nat.floor_of_nonpos (le_of_not_ge pos),Nat.cast_zero]
      positivity
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ N/(A/2^43) by positivity)
  rw [show N/(A/2^43) = 2^43*(N/A) by ring] at ceil
  unfold queryBudget
  simp only [Nat.cast_ofNat]
  push_cast
  change (⌊log (log A / z) / log (11/10)⌋₊ : ℝ) + 1 + ⌈N/(A/2^43)⌉₊ ≤ 2^43*(1+N/A+L)
  rw [show N/(A/2^43) = 2^43*(N/A) by ring]
  linarith

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

theorem adaptive_queries (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I)
    (τ : ℝ) (ht : 0 < τ) (hh : τ < 1/((2:ℕ):ℝ)) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    (∀ (C : Type) [Fintype C] (q : ℕ) (p : C → ℝ) (t : C → Tree X I q),
      (∀ c, 0 ≤ p c) → ∑ c, p c = 1 → succeeds μ f τ q p t → sqScale A N ≤ ((8:ℕ):ℝ)*q) ∧
    solves μ f τ univ (queryBudget A N) ∧ (queryBudget A N : ℝ) ≤ ((2:ℕ):ℝ)^43 * sqScale A N := by
  intro A N
  simp only [Nat.cast_ofNat] at hh ⊢
  have ha : 1 < A := by
    unfold A
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hN : 2 ≤ N := by unfold N; exact_mod_cast hn
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have unit (i) : corr μ (f i) (f i) = 1 := by
    unfold corr
    simp_rw [mul_assoc, ← sq, ← sq_abs (f i _), sign, one_pow, mul_one]
    exact mass
  refine ⟨?_,deterministic_upper μ f τ pos mass sign unit orth ht hh,scale_upper A N ha hN⟩
  intro C inst q p t hp total h
  obtain ⟨hq,common,depth⟩ := randomized_lower μ pos mass f sign unit orth τ ht hh.le hn q p hp total t h
  exact scale_lower A N ha.le hN q hq common depth

end SparseParity

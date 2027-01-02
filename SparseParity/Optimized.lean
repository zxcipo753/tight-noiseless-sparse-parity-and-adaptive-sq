module
public import SparseParity.OneRow
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {W : Type} [Fintype W] {n k : ℕ}

def rowDenom (M k : ℕ) := 2 * exp 1 * (1 + M * log 2 / k)

theorem optimized_row (d : StreamEdge W (Row n)) (root : W) (T : ℕ) (out : W → Support n k)
    (hk : 0 < k) (kn : k ≤ n) (M : ℕ) (width : Fintype.card W ≤ 2^M) :
    streamSuccess d root T out ≤ 1/(n.choose k:ℝ) +
      √(2*T*(rowDenom M k)^k / n.choose k) := by
  let u := (M:ℝ) * log 2 / k
  let r := max 1 ⌈u⌉₊
  have hr : 0 < r := le_max_left 1 ⌈u⌉₊
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 0 ≤ u := by unfold u; positivity
  have low : u ≤ r := (Nat.le_ceil u).trans (by exact_mod_cast (le_max_right 1 ⌈u⌉₊))
  have high : (r:ℝ) ≤ 1+u := by
    unfold r
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hu])
  have base : 0 ≤ 2*(r:ℝ)-1 := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have size : (Fintype.card W:ℝ) ^ (1/(r:ℝ)) ≤ exp 1 ^ k := by
    refine le_trans (rpow_le_rpow (by positivity)
      (show (Fintype.card W:ℝ) ≤ (2:ℝ)^M by exact_mod_cast width) (by positivity)) ?_
    rw [rpow_def_of_pos (by positivity),log_pow,← exp_nat_mul,exp_le_exp]
    rw [mul_one,← mul_div_assoc,mul_one,div_le_iff₀ rr]
    unfold u at low
    linarith [(div_le_iff₀ kr).mp low]
  refine (one_row d root T out kn r hr).trans (add_le_add_right (sqrt_le_sqrt ?_) _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show rowDenom M k = 2*(1+u)*exp 1 by unfold rowDenom u; ring,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ base (by linarith) k) size (by positivity) (by positivity)

theorem row_lower (M T : ℕ) (hk : 0 < k) (kn : k ≤ n) (hn : 3 ≤ n.choose k)
    (ok : (2:ℝ)/3 ≤ 1/(n.choose k:ℝ) + √(2*T*(rowDenom M k)^k / n.choose k)) :
    (n.choose k:ℝ) / (18 * (rowDenom M k)^k) ≤ T ∧
      1/18 * ((n:ℝ)/(2*exp 1*(k+M*log 2)))^k ≤ T := by
  have n3 : (3:ℝ) ≤ n.choose k := by exact_mod_cast hn
  have npos : (0:ℝ) < n.choose k := by linarith
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have den : 0 < rowDenom M k := by unfold rowDenom; positivity
  have lo : (1:ℝ)/3 ≤ √(2*T*(rowDenom M k)^k / n.choose k) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) n3]
  have h := (le_sqrt (by norm_num) (by positivity)).mp lo
  rw [le_div_iff₀ npos] at h
  have a : (n.choose k:ℝ) / (18 * (rowDenom M k)^k) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨a,le_trans ?_ a⟩
  have e : (n:ℝ)/(2*exp 1*(k+M*log 2)) = (n/k:ℝ)/rowDenom M k := by
    unfold rowDenom
    field_simp
  rw [e,div_pow]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (choose_ratio n k kn) (by positivity))
  ring

theorem successful_lower (d : StreamEdge W (Row n)) (root : W) (T : ℕ) (out : W → Support n k)
    (hk : 0 < k) (kn : k ≤ n) (hn : 3 ≤ n.choose k) (M : ℕ) (width : Fintype.card W ≤ 2^M)
    (ok : 2/3 ≤ streamSuccess d root T out) :
    (n.choose k:ℝ) / (18 * (rowDenom M k)^k) ≤ T ∧
      1/18 * ((n:ℝ)/(2*exp 1*(k+M*log 2)))^k ≤ T :=
  row_lower M T hk kn hn (ok.trans (optimized_row d root T out hk kn M width))

end SparseParity

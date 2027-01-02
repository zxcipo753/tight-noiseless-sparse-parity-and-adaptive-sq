module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace SparseParity

variable {I : Type}

/-- Binary divergence to the fair law, including deterministic endpoints. -/
theorem bit_cost (b : ℝ) (hb : |b| ≤ 1) :
    ((1+b)*Real.log (1+b) + (1-b)*Real.log (1-b)) / 2 ≤ b^2 := by
  have bound (x : ℝ) (hx : 0 ≤ x) : x * Real.log x ≤ x*(x-1) := by
    rcases hx.eq_or_lt with e|e
    · rw [← e]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos e) hx
  obtain ⟨l, r⟩ := abs_le.mp hb
  nlinarith [bound (1+b) (by linarith), bound (1-b) (by linarith)]

/-- Entropy in nats is at most the log of the message alphabet. -/
theorem entropy_capacity (s : Finset I) (p : I → ℝ) (hp : ∀ i ∈ s, 0 < p i)
    (total : ∑ i ∈ s, p i = 1) (w : ℝ) (hw : 0 < w) (size : (s.card : ℝ) ≤ w) :
    -(∑ i ∈ s, p i * Real.log (p i)) ≤ Real.log w := by
  have h : ∑ i ∈ s, (-p i * Real.log (p i) - p i * Real.log w) ≤
      ∑ i ∈ s, (w⁻¹ - p i) := by
    apply sum_le_sum
    intro i hi
    have a := hp i hi
    have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < (p i*w)⁻¹ by positivity)) a.le
    rw [Real.log_inv, Real.log_mul a.ne' hw.ne', mul_sub, mul_one,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ a.ne', one_mul] at e
    linarith
  simp only [neg_mul, sum_sub_distrib, sum_neg_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
    total] at h
  linarith [mul_le_mul_of_nonneg_right size (inv_nonneg.mpr hw.le), mul_inv_cancel₀ hw.ne']

noncomputable section

def phi (x : ℝ) := (x-1)^2/(1+x)
def slope (x : ℝ) := 1 - 4/(1+x)^2

theorem remainder (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi y - phi x - slope x * (y-x) = 4*(y-x)^2/((1+x)^2*(1+y)) := by
  unfold phi slope
  have a : 0 < 1+x := by linarith
  have b : 0 < 1+y := by linarith
  field_simp
  ring

theorem merge (s : Finset I) (q f : I → ℝ) (x : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hf : ∀ i ∈ s, 0 ≤ f i) (hx : 0 ≤ x)
    (mean : ∑ i ∈ s, q i * f i = (∑ i ∈ s, q i) * x) :
    (∑ i ∈ s, q i) * phi x ≤ ∑ i ∈ s, q i * phi (f i) := by
  have h : 0 ≤ ∑ i ∈ s, q i * (phi (f i) - phi x - slope x * (f i - x)) := by
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (hq i hi)
    rw [remainder _ _ hx (hf i hi)]
    have := hf i hi
    positivity
  simp_rw [mul_sub, mul_left_comm (q _) (slope x)] at h
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← sum_mul, mean] at h
  linarith

theorem update (x b : ℝ) (hx : 0 ≤ x) (hb : -1 ≤ b) :
    phi (x*(1+b)) ≤ phi x + slope x * x * b + 4*b^2 := by
  have hy := mul_nonneg hx (show 0 ≤ 1+b by linarith)
  have h := remainder x (x*(1+b)) hx hy
  have hd : 0 < (1+x)^2 * (1+x*(1+b)) := by positivity
  have ha : x^2 ≤ (1+x)^2 * (1+x*(1+b)) := by
    nlinarith [mul_nonneg (sq_nonneg (1+x)) hy]
  have e : 4*(x*(1+b)-x)^2/((1+x)^2*(1+x*(1+b))) ≤ 4*b^2 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg b)]
  linarith

theorem row_charge (s : Finset I) (q b : I → ℝ) (x : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hb : ∀ i ∈ s, -1 ≤ b i) (hx : 0 ≤ x)
    (center : ∑ i ∈ s, q i * b i = 0) :
    ∑ i ∈ s, q i * phi (x*(1+b i)) ≤
      (∑ i ∈ s, q i)*phi x + 4 * ∑ i ∈ s, q i * b i ^ 2 := by
  refine (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (update x _ hx (hb i hi)) (hq i hi)).trans ?_
  simp_rw [mul_add, mul_left_comm (q _) (slope x * x), mul_left_comm (q _) 4]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, center, ← mul_sum]
  simp

theorem tv_bound (s : Finset I) (q f : I → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (total : ∑ i ∈ s, q i = 1) (mass : ∑ i ∈ s, q i * f i = 1) :
    ((∑ i ∈ s, q i * |f i - 1|)/2)^2 ≤ (∑ i ∈ s, q i * phi (f i))/2 := by
  let t := (∑ i ∈ s, q i * |f i - 1|)/2
  have h : ∑ i ∈ s, 2*t*(q i * |f i - 1|) ≤
      ∑ i ∈ s, (q i * phi (f i) + t^2*(q i + q i * f i)) := by
    apply sum_le_sum
    intro i hi
    have hp : 0 < 1+f i := by linarith [hf i hi]
    have e : 2*t*|f i - 1| ≤ phi (f i) + t^2*(1+f i) := by
      unfold phi
      rw [← sub_le_iff_le_add, le_div_iff₀ hp]
      nlinarith [sq_nonneg (|f i - 1| - t*(1+f i)), sq_abs (f i - 1)]
    nlinarith [mul_le_mul_of_nonneg_left e (hq i hi)]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, total, mass] at h
  unfold t at h
  linarith

end

end SparseParity

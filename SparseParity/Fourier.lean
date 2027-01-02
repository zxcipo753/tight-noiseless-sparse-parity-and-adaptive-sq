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

variable {X I : Type} [Fintype X]

def corr (μ g f : X → ℝ) : ℝ := ∑ x, μ x * g x * f x

theorem corr_sub (μ g f h : X → ℝ) (a : ℝ) :
    corr μ (fun x => g x - a * f x) h = corr μ g h - a * corr μ f h := by
  unfold corr
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem residual (μ g f : X → ℝ) (h : corr μ f f = 1) :
    corr μ (fun x => g x - corr μ g f * f x) (fun x => g x - corr μ g f * f x) =
      corr μ g g - corr μ g f ^ 2 := by
  have e (a : ℝ) :
      corr μ (fun x => g x - a * f x) (fun x => g x - a * f x) =
        corr μ g g - 2*a*corr μ g f + a^2*corr μ f f := by
    unfold corr
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, h]; ring

theorem bessel (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (f : I → X → ℝ)
    (s : Finset I) (unit : ∀ i ∈ s, corr μ (f i) (f i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → corr μ (f i) (f j) = 0) (g : X → ℝ) :
    ∑ i ∈ s, corr μ g (f i)^2 ≤ corr μ g g := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [sum_empty]
    exact sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (pos _) (mul_self_nonneg _)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h := ih (fun j hj => unit j (mem_insert_of_mem hj))
      (fun j hj k hk => orth j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) (fun x => g x - corr μ g (f i) * f i x)
    rw [residual _ _ _ (unit i (mem_insert_self _ _))] at h
    have he : ∑ j ∈ s, corr μ (fun x => g x - corr μ g (f i) * f i x) (f j)^2 =
        ∑ j ∈ s, corr μ g (f j)^2 := by
      apply sum_congr rfl
      intro j hj
      rw [corr_sub, orth i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction), mul_zero, sub_zero]
    rw [he] at h
    linarith

theorem sq_energy (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f : I → X → ℝ) (s : Finset I) (unit : ∀ i ∈ s, corr μ (f i) (f i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → corr μ (f i) (f j) = 0)
    (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∑ i ∈ s, corr μ g (f i)^2 ≤ 1 := by
  refine (bessel μ pos f s unit orth g).trans ?_
  conv_rhs => rw [← mass]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  exact mul_le_of_le_one_right (pos _) (by nlinarith [abs_le.mp (hg x)])

def clip (u : ℝ) := max (-1) (min 1 u)

theorem clip_error (u : ℝ) : (u - clip u)^2 ≤ u^4 := by
  have h : (u - clip u)^2 ≤ u^2 ∨ clip u = u := by
    unfold clip
    rcases le_total u (-1) with h|h
    · rw [max_eq_left (min_le_of_right_le h)]
      left; nlinarith
    rcases le_total u 1 with e|e
    · right; rw [min_eq_right e, max_eq_right h]
    · left; rw [min_eq_left e, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
      nlinarith
  by_cases a : u^2 < 1
  · have hu : clip u = u := by
      unfold clip
      rw [min_eq_right (by nlinarith : u ≤ 1), max_eq_right (by nlinarith : -1 ≤ u)]
    rw [hu, sub_self]; norm_num; positivity
  rcases h with e|e
  · nlinarith [sq_nonneg (u^2-1)]
  · rw [e, sub_self]; norm_num; positivity

theorem clipping_loss (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (f : I → X → ℝ) (s : Finset I) (unit : ∀ i ∈ s, corr μ (f i) (f i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → corr μ (f i) (f j) = 0)
    (u : X → ℝ) (δ : ℝ) (hd : 0 ≤ δ) :
    (#{i ∈ s | δ < |corr μ u (f i) - corr μ (clip ∘ u) (f i)|} : ℝ) * δ^2 ≤
      ∑ x, μ x * u x ^ 4 := by
  let b := s.filter fun i => δ < |corr μ u (f i) - corr μ (clip ∘ u) (f i)|
  let v := fun x => u x - 1 * (clip ∘ u) x
  calc
    _ = ∑ _i ∈ b, δ^2 := by simp [b]
    _ ≤ ∑ i ∈ b, corr μ v (f i)^2 := by
      apply sum_le_sum
      intro i hi
      dsimp [v]
      rw [corr_sub, one_mul, ← sq_abs (corr μ u (f i) - _)]
      exact pow_le_pow_left₀ hd (mem_filter.mp hi).2.le _
    _ ≤ corr μ v v := bessel μ pos f b (fun i hi => unit i (mem_filter.mp hi).1)
      (fun i hi j hj => orth i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) v
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      dsimp [v]
      rw [one_mul, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (clip_error _) (pos _)

def potential (u v : ℝ) := u^4 + 6*v*u^2 + 3*v^2

theorem fourth_step (u a w v : ℝ) (h : a^2 ≤ w) (hv : 0 ≤ v) :
    potential (u+a) v + potential (u-a) v ≤ 2 * potential u (v+w) := by
  unfold potential
  have hw := (sq_nonneg a).trans h
  have h₂ := pow_le_pow_left₀ (sq_nonneg a) h 2
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u),
    mul_le_mul_of_nonneg_left h hv, sq_nonneg w]

/-- Conditional expectation proof for both paired and grid queries. -/
theorem signing (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (a : I → X → ℝ) (w : I → ℝ) (hw : ∀ i x, a i x ^ 2 ≤ w i)
    (hn : ∀ i, 0 ≤ w i) (s : Finset I) (u : X → ℝ) :
    ∃ σ : I → ℝ, (∀ i, |σ i| = 1) ∧
      ∑ x, μ x * (u x + ∑ i ∈ s, σ i * a i x)^4 ≤
      ∑ x, μ x * potential (u x) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨fun _ => 1, by simp [potential]⟩
  | @insert i s hi ih =>
    let cost := fun d : ℝ => ∑ x, μ x * potential (u x + d * a i x) (∑ j ∈ s, w j)
    have h : cost 1 + cost (-1) ≤ 2 * ∑ x, μ x * potential (u x) (∑ j ∈ insert i s, w j) := by
      unfold cost
      rw [← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro x _
      rw [sum_insert hi, add_comm (w i), one_mul, neg_one_mul, ← sub_eq_add_neg, ← mul_add,
          mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (fourth_step _ _ _ _ (hw i x) (sum_nonneg fun j _ => hn j)) (pos _)
    obtain ⟨d, hd, hc⟩ : ∃ d : ℝ, |d| = 1 ∧
        cost d ≤ ∑ x, μ x * potential (u x) (∑ j ∈ insert i s, w j) := by
      rcases le_total (cost 1) (cost (-1)) with e|e
      · exact ⟨1, by simp, by linarith⟩
      · exact ⟨-1, by simp, by linarith⟩
    obtain ⟨σ, hs, he⟩ := ih (fun x => u x + d * a i x)
    refine ⟨fun j => if j = i then d else σ j, fun j => by dsimp only; split; exact hd; exact hs j, ?_⟩
    refine le_trans (le_of_eq ?_) (he.trans hc)
    apply sum_congr rfl
    intro x _
    simp only [sum_insert hi, ↓reduceIte, ← add_assoc]
    have eq : ∑ j ∈ s, (if j = i then d else σ j) * a j x = ∑ j ∈ s, σ j * a j x := by
      apply sum_congr rfl
      intro j hj
      simp [show j ≠ i by rintro rfl; contradiction]
    rw [eq]

end SparseParity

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

/-- Rounding in units of tolerance. -/
theorem legal_code (x : ℝ) :
    ∃ k : ℤ, |x - 2*k| ≤ 1 ∧ (k : ℝ)^2 ≤ x^2 := by
  by_cases h : |x| ≤ 1
  · exact ⟨0, by simpa using h, by simp [sq_nonneg]⟩
  let k := ⌊(x+1)/2⌋
  have a : (k : ℝ) ≤ (x+1)/2 := Int.floor_le _
  have b : (x+1)/2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [← sq_abs, ← sq_abs x]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩

theorem rounded_query (s : Finset I) (b : I → ℝ) (τ : ℝ) (ht : 0 < τ)
    (he : ∑ i ∈ s, b i ^ 2 ≤ 1) :
    ∃ c : I → ℤ, (∀ i, |b i - 2*τ*c i| ≤ τ) ∧
      ∑ i ∈ s, (c i : ℝ)^2 ≤ 1/τ^2 := by
  choose c hc he' using fun i => legal_code (b i / τ)
  refine ⟨c, fun i => ?_, ?_⟩
  · have e := mul_le_mul_of_nonneg_right (hc i) ht.le
    rw [one_mul, ← abs_of_pos ht, ← abs_mul] at e
    rw [abs_of_pos ht] at e
    convert e using 2
    field_simp
  · refine (sum_le_sum (fun i _ => he' i)).trans ?_
    simp_rw [div_pow]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, one_mul]
    simpa using mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (sq_nonneg τ))

/-- Successful targets are separated at depth zero. Every later query may
depend arbitrarily on the answers leading to its node. -/
def separated (A : ℝ) : ℕ → Finset I → Prop
  | 0, s => s.card ≤ 1
  | q+1, s => ∃ c : I → ℤ, (∑ i ∈ s, (c i : ℝ)^2 ≤ A) ∧
      ∀ k, separated A q (s.filter fun i => c i = k)

theorem common_path (A : ℝ) (q : ℕ) (s : Finset I) (h : separated A q s) :
    (s.card : ℝ) ≤ 1 + q*A := by
  induction q generalizing s with
  | zero => simpa using (show (s.card : ℝ) ≤ 1 by exact_mod_cast (show s.card ≤ 1 from h))
  | succ q ih =>
    obtain ⟨c, he, hc⟩ := h
    have e : (s.card : ℝ) ≤ (#{i ∈ s | c i = 0} : ℝ) + ∑ i ∈ s, (c i : ℝ)^2 := by
      rw [← sum_boole, ← sum_add_distrib]
      conv_lhs => rw [← mul_one (s.card : ℝ), ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i _
      split
      · linarith [sq_nonneg (c i : ℝ)]
      · rename_i hi
        have z : 1 ≤ (c i)^2 := by
          rcases lt_or_gt_of_ne hi with a|a
          · nlinarith [show c i ≤ -1 by omega]
          · nlinarith [show c i ≥ 1 by omega]
        simp only [zero_add]
        exact_mod_cast z
    push_cast
    linarith [ih _ (hc 0)]

theorem heavy_bucket (s : Finset I) (c : I → ℤ) (A : ℝ)
    (hm : 0 < (s.card : ℝ)) (ha : (s.card : ℝ) ≤ A)
    (he : ∑ i ∈ s, (c i : ℝ)^2 ≤ A) :
    ∃ k, 0 < (#{i ∈ s | c i = k} : ℝ) ∧
      (s.card : ℝ)^3 ≤ 64*A*(#{i ∈ s | c i = k} : ℝ)^2 := by
  let m : ℝ := s.card
  let r := Real.sqrt (A/m)
  have h1 : 1 ≤ r := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact (one_le_div hm).mpr ha)
  have h2 : r^2 * m = A := by
    rw [show r^2 = A/m from Real.sq_sqrt (div_nonneg (hm.le.trans ha) hm.le)]
    exact div_mul_cancel₀ _ hm.ne'
  let d := 3*r/2
  let b := Icc (-⌊d⌋) ⌊d⌋
  have hd : 0 ≤ ⌊d⌋ := Int.floor_nonneg.mpr (by unfold d; linarith)
  have hb : (b.card : ℝ) ≤ 4*r := by
    unfold b
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    have hh := Int.floor_le d
    unfold d at hh
    linarith
  have bn : b.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, hd⟩⟩
  obtain ⟨k, _, hk⟩ := b.exists_max_image (fun j => #{i ∈ s | c i = j}) bn
  let z : ℝ := #{i ∈ s | c i = k}
  let good := s.filter (fun i => c i ∈ b)
  let bad := s.filter (fun i => ¬ c i ∈ b)
  have g : (good.card : ℝ) ≤ 4*r*z := by
    have h : good.card ≤ b.card * #{i ∈ s | c i = k} := by
      rw [card_eq_sum_card_fiberwise (s := good) (f := c) (t := b) (fun i hi => (mem_filter.mp hi).2)]
      calc
        _ ≤ ∑ _j ∈ b, #{i ∈ s | c i = k} := by
          refine sum_le_sum fun j hj => le_trans ?_ (hk j hj)
          exact card_le_card (filter_subset_filter _ (filter_subset _ _))
        _ = _ := by simp
    exact le_trans (by unfold z; exact_mod_cast h : (good.card : ℝ) ≤ b.card * z)
      (mul_le_mul_of_nonneg_right hb (by unfold z; positivity))
  have e : (bad.card : ℝ) * (2*r^2) ≤ A := calc
    _ = ∑ _i ∈ bad, 2*r^2 := by simp
    _ ≤ ∑ i ∈ bad, (c i : ℝ)^2 := by
      apply sum_le_sum
      intro i hi
      have h := (mem_filter.mp hi).2
      have l : d < |(c i : ℝ)| := by
        by_contra! hle
        apply h
        rw [mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
        exact ⟨(neg_le_abs _).trans hle, (le_abs_self _).trans hle⟩
      unfold d at l
      nlinarith [sq_abs (c i : ℝ)]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)).trans he
  have half : (bad.card : ℝ)*2 ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < r^2 by nlinarith)
    linarith
  have total : (good.card : ℝ) + bad.card = m := by
    unfold good bad m
    exact_mod_cast card_filter_add_card_filter_not (s := s) (fun i => c i ∈ b)
  have h8 : m ≤ 8*r*z := by linarith
  have hz : 0 < z := pos_of_mul_pos_right (hm.trans_le h8) (by linarith)
  refine ⟨k, hz, ?_⟩
  change m^3 ≤ 64*A*z^2
  rw [← h2]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h8 2) hm.le]

/-- Iteration of the largest-bucket path, in natural logarithms. -/
theorem depth_path (A : ℝ) (q : ℕ) (s : Finset I) (h : separated A q s)
    (hm : 0 < (s.card : ℝ)) (ha : (s.card : ℝ) ≤ A) :
    Real.log 64 + Real.log A ≤ (3/2 : ℝ)^q *
      (Real.log 64 + Real.log A - Real.log s.card) := by
  induction q generalizing s with
  | zero =>
    have hs : s.card ≤ 1 := h
    have e : Real.log s.card ≤ Real.log 1 := Real.log_le_log hm (by exact_mod_cast hs)
    rw [Real.log_one] at e
    rw [pow_zero, one_mul]
    linarith
  | succ q ih =>
    obtain ⟨c, he, hc⟩ := h
    obtain ⟨k, hk, bound⟩ := heavy_bucket s c A hm ha he
    have hz : (#{i ∈ s | c i = k} : ℝ) ≤ s.card := by exact_mod_cast card_filter_le _ _
    have hp := hm.trans_le ha
    have l := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hp.ne',
      Real.log_pow, Real.log_pow] at l
    push_cast at l
    refine (ih _ (hc k) hk (hz.trans ha)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A deterministic strategy in the centered coefficient model, with
a continuation for every possible response. -/
def robust (τ : ℝ) : ℕ → Finset I → Prop
  | 0, s => s.card ≤ 1
  | q+1, s => ∃ b : I → ℝ, (∑ i ∈ s, b i ^ 2 ≤ 1) ∧
      ∀ r : ℝ, robust τ q (s.filter fun i => |b i - r| ≤ τ)

theorem strategy_lower (τ : ℝ) (ht : 0 < τ) (q : ℕ) (s : Finset I)
    (h : robust τ q s) : separated (1/τ^2) q s := by
  have aux (t : Finset I) (sub : t ⊆ s) : separated (1/τ^2) q t := by
    induction q generalizing s t with
    | zero => exact (card_le_card sub).trans h
    | succ q ih =>
      obtain ⟨b, hb, hs⟩ := h
      obtain ⟨c, hc, he⟩ := rounded_query s b τ ht hb
      refine ⟨c, (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _)).trans he,
        fun k => ih _ (hs (2*τ*k)) _ ?_⟩
      intro i hi
      obtain ⟨hit, e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub hit, e ▸ hc i⟩
  exact aux s (Subset.refl _)

end SparseParity

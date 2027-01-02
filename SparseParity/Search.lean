module
public import SparseParity.Design
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity

variable {X I : Type} [Fintype X] [Nonempty I]
variable (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ)

def solves (s : Finset I) (q : ℕ) :=
  ∃ t : Tree X I q, ∀ i ∈ s, wins μ f τ q t i

omit [Nonempty I] in
theorem branch (s : Finset I) (q : ℕ) (ψ : Query X)
    (sub : ∀ r, solves μ f τ (survivors μ f s τ ψ r) q) : solves μ f τ s (q+1) := by
  choose t h using sub
  exact ⟨(ψ,t), fun i hi r hr => h r i (mem_filter.mpr ⟨hi,hr⟩)⟩

theorem terminal (s : Finset I) (q : ℕ) (small : s.card ≤ 1) : solves μ f τ s q := by
  induction q generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact ⟨Classical.arbitrary I, fun j hj => False.elim (by simp [h] at hj)⟩
    · exact ⟨i, fun j hj => card_le_one.mp small i hi j hj⟩
  | succ q ih =>
    exact branch μ f τ s q (askSign (fun _ => 0) (by simp)) (fun _ =>
      ih _ ((card_filter_le _ _).trans small))

theorem log_step (m n τ : ℝ) (hm : 0 < m) (hn : 2 ≤ n) (ht : 0 < τ)
    (small : 40*log 2 ≤ log (1/τ^2) - log m)
    (drop : n ≤ 1 + 7*m*exp (log (m*τ^2)/5)) :
    11/10 * (log (1/τ^2) - log m) ≤ log (1/τ^2) - log n := by
  have h := Real.log_le_log (show 0 < n by linarith)
    (show n ≤ 14*m*exp (log (m*τ^2)/5) by linarith)
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by norm_num) hm.ne',
    log_mul hm.ne' (by positivity)] at h
  have k := Real.log_le_log (by norm_num : (0:ℝ) < 14) (by norm_num : (14:ℝ) ≤ 2^4)
  rw [log_pow] at k
  push_cast at k
  rw [one_div, log_inv] at small ⊢
  linarith

variable (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0)

include pos mass sign unit orth
theorem small_search (ht : 0 < τ) (s : Finset I) (q : ℕ) (z : ℝ)
    (hz : 40 * log 2 ≤ z) (gap : 2 ≤ s.card → z ≤ log (1/τ^2) - log s.card)
    (horizon : log (1/τ^2) < (11/10:ℝ)^q * z) : solves μ f τ s q := by
  induction q generalizing s z with
  | zero =>
    apply terminal
    by_contra! h
    have a := log_nonneg (show (1:ℝ) ≤ s.card by exact_mod_cast h.le)
    rw [pow_zero, one_mul] at horizon
    linarith [gap h]
  | succ q ih =>
    by_cases h : s.card ≤ 1
    · exact terminal μ f τ _ _ h
    have hs : 2 ≤ s.card := by omega
    obtain ⟨ψ, drop⟩ := grid_drop μ pos mass f sign unit orth s hs τ ht
    apply branch μ f τ s q ψ
    intro r
    apply ih _ (11/10*z) (by linarith [log_pos (by norm_num : (1:ℝ) < 2)])
    · intro hr
      apply (mul_le_mul_of_nonneg_left (gap hs) (by norm_num : (0:ℝ) ≤ 11/10)).trans
      exact log_step _ _ _ (by exact_mod_cast (show 0 < s.card by omega)) (by exact_mod_cast hr)
        ht (hz.trans (gap hs)) (drop r)
    · rwa [pow_succ (11/10:ℝ), mul_assoc] at horizon

theorem search (ht : 0 < τ) (hh : τ < 1/2) (s : Finset I) (b q : ℕ) (z : ℝ)
    (hz : 40 * log 2 ≤ z ∧ z ≤ max (40 * log 2) (log (1/τ^2) - log s.card))
    (budget : (s.card : ℝ) ≤ (b:ℝ)*(1/τ^2/2^43) + 1/τ^2/2^40)
    (horizon : log (1/τ^2) < (11/10:ℝ)^q * z) : solves μ f τ s (q+b) := by
  induction b generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add] at budget
    apply small_search μ f τ pos mass sign unit orth ht s q z hz.1 _ horizon
    intro h
    have hpos : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
    have a := Real.log_le_log hpos budget
    rw [log_div (by positivity) (by positivity), log_pow] at a
    push_cast at a
    exact hz.2.trans (max_le (by linarith) le_rfl)
  | succ b ih =>
    by_cases h : s.card ≤ 1
    · exact terminal μ f τ _ _ h
    have hs : 2 ≤ s.card := by omega
    have e : ∃ ψ, ∀ r, ((survivors μ f s τ ψ r).card : ℝ) ≤
        (b:ℝ)*(1/τ^2/2^43) + 1/τ^2/2^40 := by
      by_cases big : 1/τ^2 ≤ 2^40 * (s.card : ℝ)
      · obtain ⟨ψ, drop⟩ := large_drop μ pos mass f sign unit orth s hs τ ht hh big
        push_cast at budget
        exact ⟨ψ, fun r => by linarith [drop r]⟩
      · refine ⟨askSign (fun _ => 0) (by simp), fun r => ?_⟩
        apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
        linarith [show (0:ℝ) ≤ (b:ℝ)*(1/τ^2/2^43) by positivity]
    obtain ⟨ψ,hψ⟩ := e
    rw [← Nat.add_assoc]
    apply branch μ f τ s _ ψ
    intro r
    let u := survivors μ f s τ ψ r
    by_cases hu : u.card ≤ 1
    · exact terminal μ f τ _ _ hu
    have a : (u.card : ℝ) ≤ s.card := Nat.cast_le.mpr (card_filter_le _ _)
    have l := Real.log_le_log (by exact_mod_cast (show 0 < u.card by omega)) a
    exact ih u ⟨hz.1,hz.2.trans (max_le_max le_rfl (sub_le_sub_left l _))⟩ (hψ r)

theorem deterministic_upper [Fintype I] (ht : 0 < τ) (hh : τ < 1/2) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    let z := max (40*log 2) (log A - log N)
    solves μ f τ univ (⌊log (log A / z) / log (11/10)⌋₊ + 1 + ⌈N / (A / 2^43)⌉₊) := by
  intro A N z
  have ha : 1 < A := by
    unfold A
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hz : 0 < z := lt_of_lt_of_le (mul_pos (by norm_num)
    (log_pos (by norm_num : (1:ℝ) < 2))) (le_max_left _ _)
  apply search μ f τ pos mass sign unit orth ht hh _ _ _ z
  · rw [card_univ]
    exact ⟨le_max_left _ _, le_rfl⟩
  · rw [card_univ]
    exact le_add_of_le_of_nonneg ((div_le_iff₀ (by unfold A; positivity : 0 < A/2^43)).mp
      (Nat.le_ceil (N/(A/2^43)))) (by positivity)
  · change log A < _
    rw [← div_lt_iff₀ hz, ← Real.log_lt_log_iff (div_pos (log_pos ha) hz) (by positivity),
        log_pow, Nat.cast_succ]
    exact (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 11/10))).mp (Nat.lt_floor_add_one _)

end SparseParity

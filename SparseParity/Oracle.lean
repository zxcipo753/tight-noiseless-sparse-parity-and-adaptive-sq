module
public import SparseParity.Adaptive
public import SparseParity.Queries
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {X I C : Type} [Fintype X]

/-- Values away from the two binary labels are never queried. -/
def Query (X : Type) := {ψ : X → ℝ → ℝ // ∀ x y, |y| = 1 → |ψ x y| ≤ 1}

def exactAnswer (μ : X → ℝ) (f : X → ℝ) (ψ : Query X) :=
  ∑ x, μ x * ψ.val x (f x)

def center (μ : X → ℝ) (ψ : Query X) :=
  ∑ x, μ x * ((ψ.val x 1 + ψ.val x (-1))/2)

def contrast (ψ : Query X) (x : X) := (ψ.val x 1 - ψ.val x (-1))/2

theorem split_answer (μ : X → ℝ) (f : X → ℝ) (hf : ∀ x, |f x| = 1) (ψ : Query X) :
    exactAnswer μ f ψ = center μ ψ + corr μ (contrast ψ) f := by
  unfold exactAnswer center corr contrast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf x) with h|h <;> rw [h] <;> ring

omit [Fintype X] in
theorem contrast_bound (ψ : Query X) (x : X) : |contrast ψ x| ≤ 1 := by
  unfold contrast
  have h := abs_le.mp (ψ.property x 1 (by norm_num))
  have k := abs_le.mp (ψ.property x (-1) (by norm_num))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def legal (μ : X → ℝ) (f : X → ℝ) (τ : ℝ) (o : Query X → ℝ) :=
  ∀ ψ, |exactAnswer μ f ψ - o ψ| ≤ τ

/-- Full real branching, padded to a fixed worst-case depth. -/
def Tree (X I : Type) : ℕ → Type
  | 0 => I
  | q+1 => Query X × (ℝ → Tree X I q)

def play (o : Query X → ℝ) : (q : ℕ) → Tree X I q → I
  | 0, t => t
  | q+1, t => play o q (t.2 (o t.1))

def wins (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) : (q : ℕ) → Tree X I q → I → Prop
  | 0, t, i => t = i
  | q+1, t, i => ∀ r, |exactAnswer μ (f i) t.1 - r| ≤ τ → wins μ f τ q (t.2 r) i

theorem wins_play (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) (q : ℕ)
    (t : Tree X I q) (i : I) (h : wins μ f τ q t i)
    (o : Query X → ℝ) (ho : legal μ (f i) τ o) : play o q t = i := by
  induction q with
  | zero => exact h
  | succ q ih => exact ih _ (h _ (ho t.1))

def succeeds [Fintype C] [DecidableEq I] (μ : X → ℝ) (f : I → X → ℝ)
    (τ : ℝ) (q : ℕ) (p : C → ℝ) (t : C → Tree X I q) :=
  ∀ i o, legal μ (f i) τ o → 2 / 3 ≤ ∑ c, if play o q (t c) = i then p c else 0

theorem coin_fix [Fintype C] [Fintype I] [DecidableEq I]
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (total : ∑ c, p c = 1)
    (out : C → I → I)
    (success : ∀ i, 2 / 3 ≤ ∑ c, if out c i = i then p c else 0) :
    ∃ c, 2 * (Fintype.card I : ℝ) / 3 ≤ (#{i | out c i = i} : ℝ) := by
  have hc : (univ : Finset C).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at total
    norm_num at total
  obtain ⟨c, _, best⟩ := univ.exists_max_image (fun c => #{i | out c i = i}) hc
  refine ⟨c, ?_⟩
  have h := sum_le_sum (s := univ) (fun i _ => success i)
  rw [sum_comm] at h
  have e : ∑ d, ∑ i, (if out d i = i then p d else 0) ≤
      ∑ d, (#{i | out c i = i} : ℝ) * p d := by
    apply sum_le_sum
    intro d hd
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast best d hd) (hp d)
  rw [← mul_sum, total] at e
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  linarith

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem fixed_separation (μ : X → ℝ) (τ : ℝ)
    (code : Query X → I → ℤ) (A : ℝ)
    (budget : ∀ ψ, ∑ i, (code ψ i : ℝ)^2 ≤ A)
    (q : ℕ) (t : Tree X I q) (s : Finset I)
    (ok : ∀ i ∈ s, play (fun ψ => center μ ψ + 2*τ*code ψ i) q t = i) :
    separated A q s := by
  induction q generalizing s with
  | zero =>
    apply card_le_one.mpr
    intro i hi j hj
    exact (show t = i from ok i hi).symm.trans (ok j hj)
  | succ q ih =>
    refine ⟨code t.1, (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sq_nonneg _)).trans (budget t.1), fun k => ?_⟩
    apply ih (t.2 (center μ t.1 + 2*τ*k))
    intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    rw [← he]
    exact ok i his

theorem randomized_lower [Fintype C] (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0)
    (τ : ℝ) (ht : 0 < τ) (small : τ ≤ 1/2) (hn : 2 ≤ Fintype.card I)
    (q : ℕ) (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (total : ∑ c, p c = 1)
    (t : C → Tree X I q) (h : succeeds μ f τ q p t) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    1 ≤ q ∧ 2*N/3 ≤ 1 + q*A ∧
    Real.log 64 + Real.log A ≤ (3/2 : ℝ)^q *
      (Real.log 64 + Real.log A - Real.log (min A N / 2)) := by
  intro A N
  choose code hc he using fun ψ : Query X =>
    rounded_query univ (fun i => corr μ (contrast ψ) (f i)) τ ht
      (sq_energy μ pos mass f univ (fun i _ => unit i) (fun i _ j _ => orth i j)
        _ (contrast_bound ψ))
  let o := fun i ψ => center μ ψ + 2*τ*code ψ i
  have hl (i) : legal μ (f i) τ (o i) := by
    intro ψ
    unfold o
    rw [split_answer μ _ (sign i), add_sub_add_left_eq_sub]
    exact hc ψ i
  obtain ⟨c, good⟩ := coin_fix p hp total (fun c i => play (o i) q (t c))
    (fun i => h i _ (hl i))
  let s := univ.filter fun i => play (o i) q (t c) = i
  have sep (u : Finset I) (hs : u ⊆ s) : separated A q u :=
    fixed_separation μ τ code A he q (t c) u (fun i hi => (mem_filter.mp (hs hi)).2)
  have big := common_path A q s (sep s (Subset.refl _))
  change 2*N/3 ≤ (s.card : ℝ) at good
  have hN : 2 ≤ N := by unfold N; exact_mod_cast hn
  refine ⟨?_, good.trans big, ?_⟩
  · by_contra! hq
    rw [show q = 0 by omega, Nat.cast_zero] at big
    linarith
  have hA : 4 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let m := min ⌊A⌋₊ s.card
  obtain ⟨u, hu, eq⟩ := exists_subset_card_eq (show m ≤ s.card from min_le_right _ _)
  have lo : min A N / 2 ≤ (u.card : ℝ) := by
    rw [eq]
    unfold m
    rw [Nat.cast_min]
    exact le_min (by linarith [Nat.lt_floor_add_one A, min_le_left A N])
      (by linarith [min_le_right A N])
  have hi : (u.card : ℝ) ≤ A := by
    rw [eq]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hm : 0 < min A N / 2 := by
    have : 2 ≤ min A N := le_min (by linarith) hN
    linarith
  exact (depth_path A q u (sep u hu) (hm.trans_le lo) hi).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hm lo) _) (by positivity))

end SparseParity

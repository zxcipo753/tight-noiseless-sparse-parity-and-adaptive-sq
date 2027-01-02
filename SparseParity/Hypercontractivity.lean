module
public import SparseParity.TwoPoint
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {n k : ℕ} {I : Type}

def seriesValue (s : I → Mask n) (c : I → ℝ) (U : Finset I) (x : Cube n) :=
  ∑ a ∈ U, c a * walsh (s a) x

def seriesEnergy (s : I → Mask n) (c : I → ℝ) (U : Finset I) (T : Mask n) (K : ℝ) :=
  ∑ a ∈ U, c a ^ 2 * K ^ (s a ∩ T).card

theorem energy_pos (s : I → Mask n) (c : I → ℝ) (U : Finset I) (T : Mask n)
    (K : ℝ) (pos : 0 ≤ K) : 0 ≤ seriesEnergy s c U T K :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg pos _)

theorem cube_flip_sum (i : Fin n) (g : Cube n → ℝ) :
    ∑ x, cubeLaw x * g x = ∑ x, cubeLaw x * ((g x + g (flip i x))/2) := by
  have e := Fintype.sum_equiv (flip_twice i).toPerm
    (fun x => cubeLaw x * g (flip i x)) (fun x => cubeLaw x * g x) (fun _ => rfl)
  simp_rw [div_eq_mul_inv,← mul_assoc,mul_add,← sum_mul,sum_add_distrib,e]
  ring

/-- Induct on separating coordinates. Within each half the unsplit
coordinates still separate the distinct characters. -/
theorem walsh_moment (s : I → Mask n) (c : I → ℝ) (r : ℕ) (hr : 0 < r)
    (T : Mask n) (U : Finset I)
    (sep : ∀ a ∈ U, ∀ b ∈ U, (∀ i ∈ T, i ∈ s a ↔ i ∈ s b) → a = b) :
    ∑ x, cubeLaw x * (seriesValue s c U x)^(2*r) ≤
      (seriesEnergy s c U T (2*r-1))^r := by
  induction T using Finset.induction_on generalizing U with
  | empty =>
    rcases U.eq_empty_or_nonempty with e|⟨a,ha⟩
    · simp [seriesValue,seriesEnergy,e,hr.ne']
    have e : U = {a} := eq_singleton_iff_unique_mem.mpr
      ⟨ha,fun b hb => sep b hb a ha (by simp)⟩
    simp only [e,seriesValue,seriesEnergy,sum_singleton,inter_empty,card_empty,pow_zero,
      mul_one,pow_mul,mul_pow,walsh_sign,← sum_mul,cube_total,one_mul,le_refl]
  | @insert i T hi ih =>
    let A := U.filter fun a => i ∉ s a
    let B := U.filter fun a => i ∈ s a
    let K : ℝ := 2*r-1
    have hk : 0 ≤ K := by unfold K; have : (1:ℝ) ≤ r := by exact_mod_cast hr
                          linarith
    have left := ih A (by
      intro a ha b hb e
      obtain ⟨ua,na⟩ := mem_filter.mp ha
      obtain ⟨ub,nb⟩ := mem_filter.mp hb
      apply sep a ua b ub
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact iff_of_false na nb
      · exact e _ hj)
    have right := ih B (by
      intro a ha b hb e
      obtain ⟨ua,na⟩ := mem_filter.mp ha
      obtain ⟨ub,nb⟩ := mem_filter.mp hb
      apply sep a ua b ub
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact iff_of_true na nb
      · exact e _ hj)
    let f := seriesValue s c A
    let g := seriesValue s c B
    have splitSum (v : I → ℝ) : ∑ a ∈ U, v a = (∑ a ∈ A, v a) + ∑ a ∈ B, v a := by
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not U (fun a => i ∈ s a) v).symm
    have add (x) : seriesValue s c U x = f x + g x := splitSum _
    have sub (x) : seriesValue s c U (flip i x) = f x - g x := by
      unfold seriesValue
      rw [splitSum,sub_eq_add_neg]
      congr 1
      · exact sum_congr rfl fun a ha => by rw [flip_out i _ (mem_filter.mp ha).2]
      · unfold g seriesValue
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun a ha => by rw [flip_in i _ (mem_filter.mp ha).2,mul_neg]
    have energy : seriesEnergy s c U (insert i T) K =
        seriesEnergy s c A T K + K * seriesEnergy s c B T K := by
      unfold seriesEnergy
      rw [splitSum,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro a ha
        have ne := (mem_filter.mp ha).2
        rw [show s a ∩ insert i T = s a ∩ T by
          ext j; by_cases e : j = i <;> simp [e,ne]]
      · apply sum_congr rfl
        intro a ha
        have mem := (mem_filter.mp ha).2
        rw [show s a ∩ insert i T = insert i (s a ∩ T) by
          ext j; by_cases e : j = i <;> simp [e,mem],card_insert_of_notMem (by simp [hi]),pow_succ]
        ring
    have m1 : ∑ x, cubeLaw x * (f x ^ 2)^r ≤ (seriesEnergy s c A T K)^r := by
      simpa only [pow_mul] using left
    have m2 : ∑ x, cubeLaw x * (K * g x ^ 2)^r ≤ (K * seriesEnergy s c B T K)^r := by
      simp_rw [mul_pow,mul_left_comm (cubeLaw _) (K^r),← mul_sum]
      simpa only [pow_mul] using mul_le_mul_of_nonneg_left right (pow_nonneg hk r)
    rw [energy,cube_flip_sum i (fun x => seriesValue s c U x ^ (2*r))]
    have hq (x : Cube n) : 0 ≤ cubeLaw x := by unfold cubeLaw; positivity
    refine le_trans ?_ (moment_add cubeLaw hq r hr (fun x => f x^2) (fun x => K*g x^2)
      (fun _ => sq_nonneg _) (fun _ => mul_nonneg hk (sq_nonneg _)) _ _
      (energy_pos _ _ _ _ _ hk) (mul_nonneg hk (energy_pos _ _ _ _ _ hk)) m1 m2)
    apply sum_le_sum
    intro x _
    rw [sub,add]
    exact mul_le_mul_of_nonneg_left (two_point r hr _ _) (hq x)

theorem hypercontractivity (c : Support n k → ℝ) (r : ℕ) (hr : 0 < r) :
    ∑ x, cubeLaw x * (∑ s, c s * walsh s.val x)^(2*r) ≤
      ((2*r-1)^k * ∑ s, (c s)^2)^r := by
  have e := walsh_moment (fun s : Support n k => s.val) c r hr univ univ
    (fun a _ b _ h => Subtype.ext (Finset.ext fun i => h i (mem_univ i)))
  simpa only [seriesValue,seriesEnergy,inter_univ,weight,mul_comm _ ((2*(r:ℝ)-1)^k),← mul_sum] using e

end SparseParity

module
public import SparseParity.Records
public import SparseParity.Moments
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k h : ℕ} {Z : Type} [Fintype Z]

def pivotEvent (I : Z → Mask n) (R : Support n h) (z : Z) : ℝ :=
  if R.val ⊆ I z then 1 else 0

theorem pivot_product (k h D : ℕ) (I : Z → Mask n) (size : ∀ z, (I z).card ≤ D)
    (q : Z → ℝ) (hq : ∀ z, 0 ≤ q z) (mass : ∑ z, q z = 1) :
    productLaw k q (pivotEvent (h := h) I) ≤ ((n-h).choose (k-h):ℝ)*D.choose h := by
  unfold productLaw
  rw [sum_comm]
  calc
    _ ≤ ∑ z, (((n-h).choose (k-h):ℝ)*q z)*(D.choose h) := by
      apply sum_le_sum
      intro z _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hq z))
      have e : #{R : Support n h | R.val ⊆ I z} ≤ ((I z).powersetCard h).card := by
        apply card_le_card_of_injOn Subtype.val
        · intro R hr; exact mem_powersetCard.mpr ⟨(mem_filter.mp hr).2,weight R⟩
        · exact Subtype.val_injective.injOn
      rw [card_powersetCard] at e
      unfold pivotEvent
      rw [sum_boole]
      exact_mod_cast e.trans (Nat.choose_le_choose _ (size z))
    _ = _ := by rw [← sum_mul,← mul_sum,mass,mul_one]

omit [Fintype Z] in
theorem pivot_detect (s : Support n k) (h : ℕ) (I : Z → Mask n) (z : Z)
    (large : h ≤ (s.val ∩ I z).card) :
    1 ≤ ∑ R ∈ inside s h, pivotEvent I R z := by
  obtain ⟨t,ht,eq⟩ := exists_subset_card_eq large
  let R : Support n h := ⟨t,mem_powersetCard.mpr ⟨subset_univ _,eq⟩⟩
  have mem : R ∈ inside s h := mem_filter.mpr ⟨mem_univ _,ht.trans inter_subset_left⟩
  have sub : R.val ⊆ I z := ht.trans inter_subset_right
  exact le_trans (by simp [pivotEvent,sub] : (1:ℝ) ≤ pivotEvent I R z)
    (single_le_sum (f := fun R => pivotEvent I R z)
      (fun _ _ => by unfold pivotEvent; split <;> norm_num) mem)

def erasedMass (p : Support n k → Z → ℝ) (L : Z → List (Support n k)) :=
  ∑ z, ∑ s : Support n k with s.val ∈ binarySpan (L z), p s z

theorem pivot_charge (h D : ℕ) (p : Support n k → Z → ℝ) (L : Z → List (Support n k))
    (size : ∀ z, (L z).length ≤ D) (q : Z → ℝ)
    (hp : ∀ s z, 0 ≤ p s z) (hq : ∀ z, 0 ≤ q z) (mass : ∑ z, q z = 1)
    (K : ℝ) (hk : 0 ≤ K) (dom : ∀ s z, p s z ≤ K*q z) :
    ∃ I : Z → Mask n, (∀ z, (I z).card ≤ D) ∧
      erasedMass p L ≤ K * (∑ d ∈ range h, (D.choose d:ℝ)) + joint p (pivotEvent (h := h) I) := by
  choose I hi low using fun z => low_pivot_count (L z)
  refine ⟨I,fun z => (hi z).trans (size z),?_⟩
  let J := ∑ d ∈ range h, (D.choose d:ℝ)
  have total : K*J = ∑ z, J * (K*q z) := by rw [← mul_sum,← mul_sum,mass]; ring
  rw [joint_swap,sum_comm (s := (univ : Finset (Support n k))),total,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  let small := univ.filter fun s : Support n k =>
    s.val ∈ binarySpan (L z) ∧ (s.val ∩ I z).card < h
  have card : (small.card : ℝ) ≤ J := by
    unfold J
    exact_mod_cast (low z h).trans (sum_le_sum (fun _ _ => Nat.choose_le_choose _ (size z)))
  have a : (∑ s ∈ small, p s z) ≤ J*(K*q z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right card (mul_nonneg hk (hq z)))
    simpa using sum_le_sum (s := small) fun s _ => dom s z
  apply le_trans _ (add_le_add_left a _)
  unfold small
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have b : 0 ≤ p s z * ∑ R ∈ inside s h, pivotEvent I R z :=
    mul_nonneg (hp _ _) (sum_nonneg fun _ _ => by unfold pivotEvent; split <;> norm_num)
  by_cases hs : s.val ∈ binarySpan (L z)
  · by_cases l : (s.val ∩ I z).card < h
    · simp [hs,l,b]
    · simpa [hs,l] using le_mul_of_one_le_right (hp s z) (pivot_detect s h I z (le_of_not_gt l))
  · simp [hs,b]

theorem record_deletion [DecidableEq Z] (hk : h ≤ k) (kn : k ≤ n) (T D : ℕ)
    (d : ℕ → Edge n Z) (p : ℕ → Support n k → Z → ℝ) (q : ℕ → Z → ℝ)
    (C K : ℝ) (hc : 0 < C) (hK : 0 ≤ K)
    (start : ∀ s, p 0 s = q 0)
    (hp : ∀ j ≤ T, ∀ s z, 0 ≤ p j s z) (hq : ∀ j ≤ T, ∀ z, 0 ≤ q j z)
    (sub : ∀ j < T, ∀ s, ∑ z, p j s z ≤ 1) (mass : ∀ j ≤ T, ∑ z, q j z = 1)
    (dom : ∀ j < T, ∀ s z, p j s z ≤ C*q j z)
    (last : ∀ s z, p T s z ≤ K*q T z)
    (step : ∀ j < T, ∀ s w, p (j+1) s w ≤ truthStep (d j) s (p j s) w)
    (refStep : ∀ j < T, q (j+1) = fairStep (d j) (q j))
    (L : Z → List (Support n k)) (size : ∀ z, (L z).length ≤ D) :
    erasedMass (p T) L ≤ K * (∑ i ∈ range h, (D.choose i:ℝ)) +
      ((n-h).choose (k-h):ℝ)*D.choose h +
      T/2 * Real.sqrt (C*((n.choose k:ℝ)*k.choose h)*n.choose h) := by
  obtain ⟨I,hi,charge⟩ := pivot_charge h D (p T) L size (q T) (hp T le_rfl)
    (hq T le_rfl) (mass T le_rfl) K hK last
  let B : ℝ := n.choose h
  let U := C*((n.choose k:ℝ)*k.choose h)
  have hb : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (hk.trans kn)
  have hu : 0 < U := mul_pos hc (mul_pos (by exact_mod_cast Nat.choose_pos kn)
    (by exact_mod_cast Nat.choose_pos hk))
  let t := Real.sqrt (U*B)/B
  have ht : 0 < t := by unfold t; positivity
  have htB : t*B = Real.sqrt (U*B) := div_mul_cancel₀ _ hb.ne'
  have ht2 : t^2*B = U := by
    apply mul_right_cancel₀ hb.ne'
    rw [mul_assoc,← sq,← mul_pow,htB,Real.sq_sqrt (by positivity)]
  let g := pivotEvent (h := h) I
  have hg (R z) : g R z ∈ Set.Icc (0:ℝ) 1 := by unfold g pivotEvent; split <;> simp
  have e := record_exposure hk T d p q C hc.le start (fun j hj => hp j hj.le)
    (fun j hj => hq j hj.le) sub (fun j hj => mass j hj.le) dom step refStep g hg t ht.le
  have pr := pivot_product k h D I hi (q T) (hq T le_rfl) (mass T le_rfl)
  have bound : joint (p T) g ≤ productLaw k (q T) g + T/2*Real.sqrt (U*B) := by
    rw [← htB]
    apply le_of_mul_le_mul_left _ ht
    change 4*t*(joint (p T) g - productLaw k (q T) g) ≤ T*(U+t^2*B) at e
    linarith [congrArg (fun x => (T:ℝ)*x) ht2]
  unfold g U B at bound
  linarith

end SparseParity

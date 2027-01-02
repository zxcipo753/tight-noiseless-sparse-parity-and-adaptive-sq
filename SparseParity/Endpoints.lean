module
public import SparseParity.Search
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {X I C : Type} [Fintype X] [Fintype I]

theorem answer_distance (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f g : X → ℝ) (hf : ∀ x, |f x| = 1) (hg : ∀ x, |g x| = 1)
    (orth : corr μ f g = 0) (ψ : Query X) :
    |exactAnswer μ f ψ - exactAnswer μ g ψ| ≤ 1 := by
  unfold exactAnswer
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, (μ x - μ x * f x * g x) := by
      apply sum_le_sum
      intro x _
      rw [← mul_sub, abs_mul, abs_of_nonneg (pos x)]
      have a := abs_sub (ψ.val x (f x)) (ψ.val x (g x))
      have b := ψ.property x _ (hf x)
      have c := ψ.property x _ (hg x)
      have l := mul_le_mul_of_nonneg_left (show |ψ.val x (f x) - ψ.val x (g x)| ≤ 2
        by linarith) (pos x)
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf x) with h|h <;>
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hg x) with k|k <;>
          rw [h,k] at l ⊢ <;> simp <;> linarith
    _ = 1 := by rw [sum_sub_distrib, mass, show ∑ x, μ x * f x * g x = 0 from orth, sub_zero]

theorem impossible [Fintype C] [DecidableEq I] (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I)
    (τ : ℝ) (ht : 1/2 ≤ τ) (q : ℕ) (p : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (total : ∑ c, p c = 1) (t : C → Tree X I q) : ¬ succeeds μ f τ q p t := by
  intro h
  obtain ⟨i,_,j,_,ne⟩ := one_lt_card.mp (show 1 < (univ : Finset I).card by rw [card_univ]; omega)
  let o := fun ψ => (exactAnswer μ (f i) ψ + exactAnswer μ (f j) ψ)/2
  have l (ψ) := abs_le.mp (answer_distance μ pos mass _ _ (sign i) (sign j) (orth i j ne) ψ)
  have a := h i o (fun ψ => by unfold o; exact abs_le.mpr ⟨by linarith [l ψ],by linarith [l ψ]⟩)
  have b := h j o (fun ψ => by unfold o; exact abs_le.mpr ⟨by linarith [l ψ],by linarith [l ψ]⟩)
  have k := add_le_add a b
  rw [← sum_add_distrib] at k
  have e : (2:ℝ)/3 + 2/3 ≤ 1 := by
    apply k.trans
    rw [← total]
    apply sum_le_sum
    intro c _
    split <;> split <;> grind
  norm_num at e

theorem exact_query [Nonempty I] (μ : X → ℝ) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) :
    solves μ f 0 univ 1 := by
  classical
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let e := Fintype.equivFin I
  let w (i : I) : ℝ := (e i).val / N^2
  let g (x : X) := ∑ i, w i * f i x
  have bound (x) : |g x| ≤ 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : I, N/N^2 := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, sign, mul_one, abs_of_nonneg (by unfold w; positivity : 0 ≤ w i)]
        exact div_le_div_of_nonneg_right (by unfold N; exact_mod_cast (e i).isLt.le) (sq_nonneg _)
      _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul]; change N*(N/N^2) = 1; field_simp
  have ans (i) : exactAnswer μ (f i) (askSign g bound) = w i := by
    rw [ask_corr]
    have iden : corr μ g (f i) = ∑ j, w j * corr μ (f j) (f i) := by
      unfold g corr
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [iden, sum_eq_single i, unit, mul_one]
    · intro j _ ne; rw [orth j i ne, mul_zero]
    · simp
  apply branch μ f 0 univ 0 (askSign g bound)
  intro r
  apply terminal
  apply card_le_one.mpr
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  rw [ans] at a b
  have h : w i = w j := by linarith [abs_le.mp a, abs_le.mp b]
  apply e.injective
  apply Fin.ext
  exact_mod_cast (div_left_inj' (by positivity : N^2 ≠ 0)).mp h

end SparseParity

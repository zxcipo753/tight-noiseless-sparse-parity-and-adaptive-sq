module
public import SparseParity.PolyTradeoff
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
noncomputable section
open Finset Real
open scoped symmDiff Classical
namespace SparseParity
variable {n d : ℕ}

theorem monomial_cancel (s m v : Mask n) (ne : ¬ m ⊆ s) :
    ∏ x ∈ m.powerset, (if s ⊆ x ∪ v then (-1:ℝ) else 1) = 1 := by
  obtain ⟨j,hj,out⟩ := not_subset.mp ne
  let g := fun x => if s ⊆ x ∪ v then (-1:ℝ) else 1
  have e (x) : g (insert j x) = g x := by
    have eq : s ⊆ insert j x ∪ v ↔ s ⊆ x ∪ v := by
      constructor
      · intro a i hi
        have ij : i ≠ j := fun h => out (h ▸ hi)
        simpa [ij] using a hi
      · exact fun a => a.trans (union_subset_union (subset_insert _ _) (Subset.refl _))
    simp only [g,eq]
  change ∏ x ∈ m.powerset, g x = 1
  rw [← insert_erase hj,prod_powerset_insert (notMem_erase _ _)]
  simp_rw [e]
  rw [← sq,← prod_pow]
  apply prod_eq_one
  intro x _
  unfold g
  split <;> norm_num

theorem monomial_survives (f : Coeff n d) (m : Monomial n d) (hm : m ∈ f)
    (maximal : ∀ s ∈ f, s.val.card ≤ m.val.card) (v : Mask n) (hv : v ⊆ m.valᶜ) :
    ∃ x ∈ m.val.powerset, signEval f (x ∪ v) ≠ 1 := by
  have p : ∏ x ∈ m.val.powerset, signEval f (x ∪ v) = -1 := by
    unfold signEval
    rw [prod_comm,prod_eq_single m]
    · rw [prod_eq_single m.val]
      · rw [ite_eq_left subset_union_left]
      · intro x hx ne
        have b : ¬ m.val ⊆ x ∪ v := by
          intro h
          exact ne (Subset.antisymm (mem_powerset.mp hx) (fun i hi =>
            (mem_union.mp (h hi)).resolve_right fun e => mem_compl.mp (hv e) hi))
        exact ite_eq_right b
      · simp
    · intro s hs ne
      exact monomial_cancel _ _ _ (fun e => ne (Subtype.ext
        (eq_of_subset_of_card_le e (maximal s hs)).symm))
    · exact fun e => (e hm).elim
  by_contra! e
  rw [prod_eq_one e] at p
  norm_num at p

def polyLabel (f : Coeff n d) (x : Mask n) := decide (signEval f x = -1)

theorem poly_distance (f g : Coeff n d) (ne : f ≠ g) :
    (2:ℝ)^n ≤ (2:ℝ)^d * ∑ x, (if polyLabel f x ≠ polyLabel g x then (1:ℝ) else 0) := by
  have nonempty : (f ∆ g).Nonempty := by
    by_contra! a
    apply ne
    ext i
    have e : i ∉ (f ∆ g) := by simp [a]
    rw [mem_symmDiff] at e
    tauto
  obtain ⟨m,hm,best⟩ := (f ∆ g).exists_max_image (fun s => s.val.card) nonempty
  let bad := fun x => if polyLabel f x ≠ polyLabel g x then (1:ℝ) else 0
  have one (v) (hv : v ∈ m.valᶜ.powerset) : 1 ≤ ∑ x ∈ m.val.powerset, bad (x ∪ v) := by
    obtain ⟨x,hx,hit⟩ := monomial_survives (f ∆ g) m hm best v (mem_powerset.mp hv)
    have diff : polyLabel f (x ∪ v) ≠ polyLabel g (x ∪ v) := by
      intro eq
      simp [polyLabel] at eq
      rw [eval_add] at hit
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign_abs f (x ∪ v)) with a|a <;>
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign_abs g (x ∪ v)) with b|b <;>
        first | (norm_num [a,b] at hit; done) | (norm_num [a,b] at eq)
    refine le_trans ?_ (single_le_sum (f := fun x => bad (x ∪ v))
      (fun _ _ => by unfold bad; split <;> norm_num) hx)
    simp [bad,diff]
  have e := sum_le_sum one
  rw [sum_const,card_powerset,card_compl,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow,
    Nat.cast_ofNat,sum_comm,← mask_split m.val bad] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^d))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := m.property; omega)

theorem poly_collision (f g : Coeff n d) (ne : f ≠ g) :
    (∑ a, polyWeight f a * (if polyLabel g a.1 = a.2 then 1 else 0)) ≤
      exp (-(1/(2:ℝ)^d)) := by
  rw [poly_planted]
  refine le_trans ?_ (add_one_le_exp _)
  have e := poly_distance f g ne
  have eq : (∑ x, if polyLabel f x ≠ polyLabel g x then (1:ℝ) else 0) +
      (∑ x, if polyLabel g x = polyLabel f x then (1:ℝ) else 0) = 2^n := by
    rw [← sum_add_distrib]
    have a (x) : (if polyLabel f x ≠ polyLabel g x then (1:ℝ) else 0) +
        (if polyLabel g x = polyLabel f x then 1 else 0) = 1 := by
      by_cases h : polyLabel g x = polyLabel f x
      · simp [h]
      · simp [h,Ne.symm h]
    simp_rw [a]
    simp [Mask,Fintype.card_finset]
  change (∑ x, if polyLabel g x = polyLabel f x then (1:ℝ) else 0) / (2:ℝ)^n ≤ _
  field_simp
  linarith [congrArg (fun x : ℝ => (2:ℝ)^d*x) eq]

end SparseParity

module
public import SparseParity.Slices
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {n d : ℕ}

theorem energy_moment (A : Mask n) (h : ℕ) (hp : 0 < h) (hl : 128*h ≤ n) (hu : n ≤ 256*h)
    (p : ℕ) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ)
    (hw : ∀ f, 0 ≤ w f) (inv : invariantWeight A S w) (rank : S.card + p ≤ h.choose d) :
    ∑ f, w f * sliceEnergy A f ^ p ≤ energyRate A h ^ p * ∑ f, w f := by
  induction p generalizing S w with
  | zero => simp
  | succ p ih =>
    have step (x) (hx : x ∈ A.powerset) := ih (insert x S) (fun f => w f * sliceSum A f x ^ 2)
      (fun f => mul_nonneg (hw f) (sq_nonneg _))
      (invariant_step A S w inv x (mem_powerset.mp hx))
      (by have := card_insert_le x S; omega)
    have e := sum_le_sum step
    rw [← mul_sum] at e
    have rate : 0 ≤ energyRate A h := by unfold energyRate; positivity
    have b := e.trans (mul_le_mul_of_nonneg_left
      (slice_average A S w hw inv h hp hl hu (by omega)) (pow_nonneg rate p))
    rw [sum_comm,← mul_assoc,← pow_succ] at b
    simp_rw [← sum_mul,← mul_sum] at b
    simp_rw [pow_succ' (sliceEnergy _ _),← mul_assoc]
    exact b

theorem energy_rate (A : Mask n) (ha : A.card = n/2) (h : ℕ) (hp : 0 < h) (hl : 128*h ≤ n) :
    (2:ℝ)^(4*h) * energyRate A h * A.powerset.card ≤ ((2:ℝ)^n)^2 := by
  have e : Aᶜ.card = n-n/2 := by rw [Finset.card_compl,ha,Fintype.card_fin]
  let a := n/2
  let b := n-n/2
  have size : 2^a * 2^b = (2:ℝ)^n := by rw [← pow_add,show a+b = n by unfold a b; omega]
  have l : (2:ℝ)^(4*h)*2 ≤ 2^b := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by unfold b; omega)
  have r : (2:ℝ)^(4*h)*2^(11*h)*2 ≤ 2^a := by rw [← pow_add,← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by unfold a; omega)
  unfold energyRate
  simp only [card_powerset,ha,e,Nat.cast_pow,Nat.cast_ofNat]
  rw [← size]
  change 2^(4*h)*(2^a*2^b + 2^(11*h)*((2:ℝ)^b)^2)*2^a ≤ _
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ ((2:ℝ)^a)^2 * 2^b by positivity),
    mul_le_mul_of_nonneg_right r (show 0 ≤ (2:ℝ)^a * (2^b)^2 by positivity)]

theorem bias_energy (A : Mask n) (f : Coeff n d) :
    polyBias f ^ 2 * ((2:ℝ)^n)^2 ≤ (A.powerset.card:ℝ) * sliceEnergy A f := by
  unfold polyBias
  simp only [Nat.cast_ofNat]
  rw [div_pow,div_mul_cancel₀ _ (by positivity),mask_split A]
  have h := sum_mul_sq_le_sq_mul_sq A.powerset (fun _ => (1:ℝ)) (sliceSum A f)
  simpa only [sliceEnergy,sliceSum,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using h

def exceptional (n d h : ℕ) :=
  univ.filter fun f : Coeff n d => 1 < (2:ℝ)^h * |polyBias f|

theorem bias_moment (n d h : ℕ) (hp : 0 < h) (hl : 128*h ≤ n) (hu : n ≤ 256*h) :
    ((exceptional n (d+1) h).card:ℝ) * 2^(2*h*h.choose d) ≤ 2^dimPoly n (d+1) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Mask n))
    (show n/2 ≤ (univ : Mask n).card by simp; omega)
  let p := h.choose d
  let R := energyRate A h
  let B := exceptional n (d+1) h
  have rp : 0 < R := by unfold R energyRate; simp only [card_powerset]; positivity
  have high : ∑ f : Coeff n (d+1), sliceEnergy A f^p ≤ R^p * 2^dimPoly n (d+1) := by
    simpa only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,polynomial_count,
      Nat.cast_pow,Nat.cast_ofNat] using
      energy_moment A h hp hl hu p ∅ (fun _ : Coeff n (d+1) => 1) (fun _ => zero_le_one)
        (fun _ _ _ _ _ _ => rfl) (by simp [p])
  have bad (f) (hf : f ∈ B) : R^p * (2:ℝ)^(2*h*p) ≤ sliceEnergy A f^p := by
    have e := (mem_filter.mp hf).2
    have ee := pow_le_pow_left₀ (by norm_num) e.le 2
    rw [one_pow,mul_pow,sq_abs,← pow_mul,Nat.mul_comm h 2] at ee
    have j := bias_energy A f
    have k := energy_rate A ha h hp hl
    have a : (0:ℝ) < A.powerset.card := by rw [card_powerset]; positivity
    rw [pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(2*h)*A.powerset.card by positivity)
    refine le_trans (le_of_eq ?_) (k.trans ((le_mul_of_one_le_left (by positivity) ee).trans ?_))
    · rw [show 4*h = 2*h+2*h by omega,pow_add]
      unfold R
      ring
    · linarith [mul_le_mul_of_nonneg_left j (show 0 ≤ (2:ℝ)^(2*h) by positivity)]
  have e := (sum_le_sum bad).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun f _ _ => pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) p)).trans high)
  rw [sum_const,nsmul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (pow_pos rp p)
  rw [mul_left_comm]
  exact e

end SparseParity

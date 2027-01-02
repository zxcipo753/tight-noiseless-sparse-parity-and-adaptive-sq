module
public import SparseParity.PolyScale
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity
variable {W : Type} [Fintype W] {n d M T : ℕ}

theorem polynomial_barrier (edge : StreamEdge W (PolyRow n)) (root : W)
    (out : W → Coeff n (d+1)) (width : Fintype.card W ≤ 2^M)
    (ok : 2/3 ≤ polySuccess edge root T out)
    (h s : ℕ) (hs : 2 ≤ s) (hd : d ≤ h) (hl : 128*h ≤ n) (hu : n ≤ 256*h)
    (sl : 128*s ≤ h) : s*s*h.choose d < M ∨ 2^s < T := by
  by_contra! fail
  let p := h.choose d
  have hp : 1 ≤ p := Nat.choose_pos hd
  let H := (2:ℝ)^(16*s*p)
  let E := (exceptional n (d+1) h).card
  let N := (2:ℝ)^dimPoly n (d+1)
  have hh : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hpos : 0 < h := by omega
  have a := polynomial_interval edge root T out H hh s h
  have c := poly_cost hs sl p E (dimPoly n (d+1)) hp
    (exceptional_nonempty n (d+1) h hpos) (bias_moment n d h hpos hl hu)
  let F := fun j => intervalFactor (1+2^(s+1)/(2:ℝ)^h) H (Fintype.card W) j s
  have big : 4 ≤ (2:ℝ)^s := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact pow_le_pow_right₀ (by norm_num) hs
  have np : 0 < N := by unfold N; positivity
  have small := interval_small T (2^s) N H (4*H^3*((2^s*E:ℕ):ℝ)) F big np
    (by exact_mod_cast fail.2) c.1 c.2
    (fun t ht => poly_factor hs sl (ht.trans fail.2) p hp width fail.1)
  exact small.not_ge ((mul_le_mul_of_nonneg_right ok np.le).trans a)

def memoryConstant (d : ℕ) := 65536*256*degreeFactor d

/-- Equation (17) for every positive fixed degree, with explicit constants. -/
theorem polynomial_tradeoff (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] (edge : StreamEdge W (PolyRow n))
      (root : W) (out : W → Coeff n (d+1)) (M T : ℕ), Fintype.card W ≤ 2^M →
      ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ polySuccess edge root T out →
      n*dimPoly n (d+1) < memoryConstant d * M ∨ ((2:ℕ):ℝ)^((n:ℝ)/((65536:ℕ):ℝ)) < T := by
  filter_upwards [eventually_ge_atTop (128*(d+256))] with n hn
  intro W fw edge root out M T width ok
  simp only [Nat.cast_ofNat] at ok ⊢
  let h := n/128
  let s := h/128
  have hp : 0 < h := by unfold h; omega
  have hd : d ≤ h := by unfold h; omega
  have hl : 128*h ≤ n := by unfold h; omega
  have hu : n ≤ 256*h := by unfold h; omega
  have hs : 2 ≤ s := by unfold s h; omega
  have hv : h ≤ 256*s := by unfold s h; omega
  have nv : n ≤ 65536*s := by omega
  rcases polynomial_barrier edge root out width ok h s hs hd hl hu (by unfold s; omega) with a|a
  · left
    have b := dimension_growth n d h hp hd hu
    have c : 0 < memoryConstant d := by
      have : 0 < d^d := by cases d <;> simp
      unfold memoryConstant degreeFactor
      positivity
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left a c)
    refine (Nat.mul_le_mul nv (b.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (degreeFactor d) hv)))).trans_eq ?_
    unfold memoryConstant
    ring
  · right
    refine lt_of_le_of_lt ?_ (show ((2^s:ℕ):ℝ) < T by exact_mod_cast a)
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ s*65536)

end SparseParity

module
public import SparseParity.PolyBuffer
public import SparseParity.Hypercontractivity
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {W R S A : Type} [Fintype S] [Fintype R] [Fintype A] [Nonempty A]

/-- The two tuple inequalities in (7), with no prefix hypothesis. -/
theorem tuple_moment (q : R → ℝ) (D : S → R → ℝ) (erase : A → S → Prop)
    (p : ℕ) (G : ℝ) (hq : ∀ x, 0 ≤ q x) (hd : ∀ s x, 0 ≤ D s x) (hg : 0 ≤ G)
    (I : Finset (Fin p → S))
    (tail : ∀ b : S → ℝ, (∀ s, 0 ≤ b s) →
      (univ.inf' univ_nonempty (fun a => ∑ s, if erase a s then 0 else b s))^p ≤
        ∑ v ∈ I, ∏ i, b (v i))
    (leaf : ∀ v ∈ I, ∑ x, q x * ∏ i, D (v i) x ≤ G) :
    rowMoment q D erase p G := by
  intro f hf
  choose a ha using fun x => exists_mem_eq_inf' (univ_nonempty : (univ : Finset A).Nonempty)
    (fun u => ∑ s, if erase u s then 0 else f s * D s x)
  refine ⟨a,le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (show (∑ s, if erase (a x) s then 0 else f s * D s x)^p ≤ ∑ v ∈ I, ∏ i, f (v i) * D (v i) x by
      rw [← (ha x).2]
      exact tail _ (fun s => mul_nonneg (hf s) (hd s x))) (hq x)) ?_⟩
  simp_rw [prod_mul_distrib,mul_sum]
  rw [sum_comm,Fintype.sum_pow,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun v _ _ => mul_nonneg hg (prod_nonneg fun i _ => hf (v i))))
  apply sum_le_sum
  intro v hv
  simp_rw [mul_left_comm (q _) (∏ i, f (v i)),← mul_sum]
  rw [mul_comm G]
  exact mul_le_mul_of_nonneg_left (leaf v hv) (prod_nonneg fun i _ => hf _)

variable [Inhabited R] [Fintype W]

theorem interval_lemma (d : StreamEdge W R) (q : R → ℝ) (h : History W R)
    (D : S → R → ℝ) (erase : A → S → Prop) (m : ℕ) (G H : ℝ)
    (hq : ∀ x, 0 ≤ q x) (mq : ∑ x, q x = 1)
    (hd : ∀ s x, 0 ≤ D s x) (mp : ∀ s, ∑ x, q x * D s x = 1)
    (hg : 0 ≤ G) (hh : 1 ≤ H) (I : Finset (Fin (m+1) → S))
    (tail : ∀ b : S → ℝ, (∀ s, 0 ≤ b s) →
      (univ.inf' univ_nonempty (fun a => ∑ s, if erase a s then 0 else b s))^(m+1) ≤
        ∑ v ∈ I, ∏ i, b (v i))
    (leaf : ∀ v ∈ I, ∑ x, q x * ∏ i, D (v i) x ≤ G)
    (T : ℕ) (out : W → S) (B : ℕ → ℝ) :
    let P := fun s x => q x * D s x
    (∀ j < T, eraseBudget d q h P H erase (j+1) (B (j+1))) →
    ∑ s, massOf d (P s) 0 T h (fun l => out (l T).1 = s) ≤
      H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        (Fintype.card S * intervalFactor G H (Fintype.card W) (j+1) m + ((j+1:ℕ):ℝ)*B (j+1)) :=
  interval_bound d q h D erase m G H hq mq hd mp hg hh
    (tuple_moment q D erase _ G hq hd hg I tail leaf) T out B

theorem bounded_degree {n : ℕ} (c : Mask n → ℝ) (U : Finset (Mask n)) (k r : ℕ)
    (hr : 0 < r) (deg : ∀ a ∈ U, a.card ≤ k) :
    ∑ x, cubeLaw x * (∑ s ∈ U, c s * walsh s x)^(2*r) ≤
      ((2*r-1)^k * ∑ s ∈ U, (c s)^2)^r := by
  have e := walsh_moment id c r hr univ U (fun a _ b _ h => Finset.ext fun i => h i (mem_univ i))
  have hp : 1 ≤ 2*(r:ℝ)-1 := by linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  refine e.trans (pow_le_pow_left₀ (energy_pos _ _ _ _ _ (by linarith)) ?_ r)
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [inter_univ,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (deg a ha)) (sq_nonneg _)

theorem appendix_rows (n d : ℕ) :
    let D := dimPoly n d
    let r := ⌈((2:ℕ):ℝ)^d*(D*log ((2:ℕ):ℝ)+log ((4:ℕ):ℝ))⌉₊
    Fintype.card (Tape n r) = 2^(r*(n+1)) ∧
      ∀ f : Coeff n d, ((3:ℕ):ℝ)/((4:ℕ):ℝ) ≤ massOf (writeRow n r) (polyWeight f) 0 r (seed _ default)
        (fun l => readTape n d r (l r).1 = f) := by
  intro D r
  simp only [Nat.cast_ofNat]
  constructor
  · simp only [Tape,PolyRow,Mask,Fintype.card_fun,Fintype.card_prod,Fintype.card_finset,
      Fintype.card_fin,Fintype.card_bool,← pow_succ,← pow_mul,Nat.mul_comm r]
  intro f
  have low : (D:ℝ)*log 2+log 4 ≤ (r:ℝ)/2^d :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      have h := Nat.le_ceil (((2:ℕ):ℝ)^d*(D*log ((2:ℕ):ℝ)+log ((4:ℕ):ℝ)))
      simp only [Nat.cast_ofNat] at h
      dsimp only [r]
      simp only [Nat.cast_ofNat]
      convert h)
  have bound : (2:ℝ)^D * exp (-(1/(2:ℝ)^d))^r ≤ 1/4 := by
    rw [← exp_nat_mul,← exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul,← exp_add,
      one_div (4:ℝ),← exp_log (by norm_num : (0:ℝ)<4),← exp_neg,exp_le_exp]
    simp only [exp_log (by norm_num : (0:ℝ)<2)]
    rw [mul_neg,← mul_div_assoc,mul_one]
    linarith
  have a := tape_success (r := r) f default
  unfold D at bound
  linarith

end SparseParity

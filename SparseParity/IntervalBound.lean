module
public import SparseParity.Target
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity

def intervalFactor (G H : ℝ) (w t n : ℕ) :=
  (G^t * (w:ℝ)^2 / H^n) ^ (1 / ((n+1:ℕ):ℝ))

theorem factor_power (G H N : ℝ) (hg : 0 ≤ G) (hh : 0 < H) (w t n : ℕ) :
    (N * intervalFactor G H w t n)^(n+1) =
      (N/H)^n * ((w:ℝ)^2 * (N * G^t)) := by
  unfold intervalFactor
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
      Real.rpow_one,div_pow,pow_succ N]
  ring

variable {W R S A : Type} [Fintype R] [Fintype S] [Inhabited R] [Fintype W]
variable (d : StreamEdge W R) (q : R → ℝ) (h : History W R)

theorem listed_bound [Nonempty A] (D : S → R → ℝ) (erase : A → S → Prop)
    (n : ℕ) (G H : ℝ) (hq : ∀ x, 0 ≤ q x) (mq : ∑ x, q x = 1)
    (hd : ∀ s x, 0 ≤ D s x) (mp : ∀ s, ∑ x, q x * D s x = 1)
    (hg : 0 ≤ G) (hh : 0 < H) (moment : rowMoment q D erase (n+1) G)
    (i t : ℕ) (hi : i < t) (B : ℝ) :
    let P := fun s x => q x * D s x
    eraseBudget d q h P H erase t B →
    ∑ s, massOf d (P s) 0 t h (listedHere d q P H i t s) ≤
      Fintype.card S * intervalFactor G H (Fintype.card W) t n + t*B := by
  intro P budget
  have hp (s x) : 0 ≤ P s x := mul_nonneg (hq x) (hd s x)
  choose L z hz cost val using single_target d q h D erase (n+1) G H hq hd hg moment i t
  refine (realized_coupling d q h P hp H erase i t hi L B budget).trans (add_le_add_left ?_ _)
  let b := listSize d q P H i t
  let r := pairProb d q h i t
  let w := fun y => r y * b y
  have hb (y) : 0 ≤ b y := by unfold b listSize; positivity
  have hw (y) : 0 ≤ w y := mul_nonneg (mass_pos _ _ _ _ _ hq _) (hb y)
  have total : ∑ y, w y ≤ (Fintype.card S : ℝ)/H := by
    rw [le_div_iff₀ hh,mul_comm]
    have e := joint_list_charge d q H P hq mq hp mp i t hi.le h
    unfold w r b pairProb listSize
    rw [Fintype.sum_prod_type]
    simpa only [pairView,min_eq_left hi.le,Prod.mk.injEq] using e
  have last : ∑ y, w y * (z y)^(n+1) ≤ (Fintype.card W:ℝ)^2 * (Fintype.card S * G^t) := by
    have e (y) : w y * (z y)^(n+1) ≤ (Fintype.card S:ℝ) * G^t := by
      unfold w
      rw [mul_right_comm,mul_comm _ (b y)]
      have bound : b y ≤ Fintype.card S := by
        unfold b listSize
        exact_mod_cast card_filter_le _ _ |>.trans_eq (card_univ)
      exact (mul_le_mul_of_nonneg_left (cost y) (hb y)).trans
        (mul_le_mul_of_nonneg_right bound (pow_nonneg hg t))
    simpa [Fintype.card_prod,sq] using sum_le_sum (s := univ) fun y _ => e y
  have eq (y) : survivor d q h P H erase i t y (L y) = w y * z y := val y
  simp_rw [eq]
  apply le_of_pow_le_pow_left₀ (n := n+1) (by omega) (by unfold intervalFactor; positivity)
  rw [factor_power _ _ _ hg hh]
  exact (weighted_power w z hw hz n).trans
    (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun y _ => hw y) total n) last
      (sum_nonneg fun y _ => mul_nonneg (hw y) (pow_nonneg (hz y) _)) (by positivity))

omit [Fintype W] in
theorem failure_prefix (p : R → ℝ) (hp : ∀ x, 0 ≤ p x) (mp : ∑ x, p x = 1)
    (H : ℝ) (i t T : ℕ) (hi : i < t) (ht : t ≤ T) :
    let E := fun l => passed d q p H 0 t l ∧ listed d q p H t i (l i).1 (l t).1
    massOf d p 0 T h E ≤ massOf d p 0 t h E := by
  intro E
  unfold massOf
  rw [path_cut d p 0 T h t (Nat.zero_le _) ht]
  apply path_mono d p 0 t h hp
  intro l _
  refine le_trans ?_ (path_const d p t T l (@ite ℝ (E l) (Classical.propDecidable _) 1 0) mp).le
  apply path_mono d p t T l hp
  intro m hm
  have imp : E m → E l := by
    intro e
    constructor
    · intro a b ha hab hb
      rw [← hm a (by omega),← hm b hb.le]
      exact e.1 a b ha hab hb
    · rw [← hm i hi.le,← hm t le_rfl]
      exact e.2
  by_cases e : E m
  · simp [e,imp e]
  · simp [e]; split <;> norm_num
end SparseParity

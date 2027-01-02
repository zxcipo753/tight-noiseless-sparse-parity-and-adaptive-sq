module
public import SparseParity.PolyBuffer
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {W R : Type} [Fintype R] {n d : ℕ}

theorem path_ratio (edge : StreamEdge W R) (q p : R → ℝ) (h : History W R)
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (le : ∀ a, p a ≤ 2*q a)
    (t : ℕ) (g : History W R → ℝ) (hg : ∀ l, 0 ≤ g l) :
    pathEval edge p 0 t h g ≤ 2^t * pathEval edge q 0 t h g := by
  induction t generalizing g with
  | zero => simp [pathEval]
  | succ t ih =>
    simp only [pathEval,ite_eq_left (Nat.zero_le _)]
    refine le_trans (ih _ (fun _ => sum_nonneg fun a _ => mul_nonneg (hp _) (hg _))) ?_
    rw [pow_succ,mul_assoc,← path_scale edge q 0 t h 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply path_mono edge q 0 t h hq
    intro l _
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le x) (hg _)

theorem poly_counting (edge : StreamEdge W (PolyRow n)) (root : W)
    (out : W → Coeff n d) (t : ℕ) (ok : 2/3 ≤ polySuccess edge root t out) :
    dimPoly n d ≤ t := by
  have pos (a : PolyRow n) : 0 ≤ polyFair a := by unfold polyFair; positivity
  have one (f : Coeff n d) := path_ratio edge polyFair (polyWeight f) (seed _ root) pos
    (fun a => mul_nonneg (pos a) (poly_range f a).1)
    (fun a => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (poly_range f a).2 (pos a))
    t (fun l => if out (l t).1 = f then 1 else 0) (fun _ => by split <;> norm_num)
  have e := sum_le_sum (s := univ) (fun f _ => one f)
  rw [← mul_sum,← path_sum] at e
  have a : ∑ f, massOf edge (polyWeight f) 0 t (seed _ root) (fun l => out (l t).1 = f) ≤ 2^t := by
    refine le_trans ?_ (e.trans ?_)
    · apply sum_le_sum
      intro f _
      apply path_mono edge _ _ _ _ (fun x => mul_nonneg (pos x) (poly_range f x).1)
      intro l _
      by_cases eq : out (l t).1 = f <;> simp [eq]
    · simp [path_const edge polyFair 0 t (seed _ root) 1 (poly_total n)]
  unfold polySuccess at ok
  simp only [Nat.cast_ofNat] at ok
  rw [le_div_iff₀ (by positivity)] at ok
  by_contra! bad
  have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show t+1 ≤ dimPoly n d from bad)
  rw [pow_succ] at b
  linarith [show (0:ℝ) < 2^t by positivity]

theorem polynomial_linear (n d : ℕ) (hn : 0 < n) :
    let D := dimPoly n (d+1)
    ∃ (W : Type) (_ : Fintype W) (edge : StreamEdge W (PolyRow n))
      (root : W) (out : W → Coeff n (d+1)) (t : ℕ),
      Fintype.card W ≤ 2^(6*2^(d+1)*n*D) ∧ D ≤ t ∧ t ≤ 3*2^(d+1)*D ∧
      ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ polySuccess edge root t out ∧
      ∀ f, ((3:ℕ):ℝ)/((4:ℕ):ℝ) ≤ massOf edge (polyWeight f) 0 t (seed _ root) (fun l => out (l t).1 = f) := by
  intro D
  simp only [Nat.cast_ofNat]
  let r := 2^(d+1)*(D+2)
  have hd : 1 ≤ D := hn.trans_le (dimension_linear n d)
  have le : r ≤ 3*2^(d+1)*D := by
    unfold r
    nlinarith [Nat.mul_le_mul_left (2^(d+1)) hd]
  obtain ⟨size,good⟩ := polynomial_buffer n (d+1)
  have ok : 2/3 ≤ polySuccess (writeRow n r) default r (readTape n (d+1) r) := by
    unfold polySuccess
    simp only [Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    have a := sum_le_sum (s := univ) fun f _ => good f
    rw [sum_const,card_univ,polynomial_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at a
    refine le_trans ?_ a
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  refine ⟨Tape n r,inferInstance,writeRow n r,default,readTape n (d+1) r,r,?_,
    poly_counting _ _ _ _ ok,le,ok,good⟩
  refine size.le.trans (Nat.pow_le_pow_right (by decide) ?_)
  change r*(n+1) ≤ _
  exact (Nat.mul_le_mul le (show n+1 ≤ 2*n by omega)).trans_eq (by ring)

end SparseParity

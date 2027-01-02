module
public import SparseParity.Paths
public import Mathlib.Analysis.MeanInequalitiesPow
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {Y X S W R : Type} [Fintype X] [Fintype Y] [Fintype S]

/-- The mean on a null fiber is zero. No positivity of the reference law
on unreachable states is required. -/
theorem fiber_mean (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (f : X → S → ℝ)
    (hf : ∀ x s, 0 ≤ f x s) (p : ℕ) :
    ∃ u : S → ℝ, (∀ s, 0 ≤ u s) ∧
      (∀ s, (∑ x, q x) * u s = ∑ x, q x * f x s) ∧
      (∑ x, q x) * (∑ s, u s)^p ≤ ∑ x, q x * (∑ s, f x s)^p := by
  let m := ∑ x, q x
  have hm : 0 ≤ m := sum_nonneg fun x _ => hq x
  rcases hm.eq_or_lt with z|pos
  · have e (x) : q x = 0 := le_antisymm
      ((single_le_sum (f := q) (fun i _ => hq i) (mem_univ x)).trans z.ge) (hq x)
    exact ⟨fun _ => 0,by simp [e]⟩
  let w := fun x => m⁻¹ * q x
  have hw (x) : 0 ≤ w x := mul_nonneg (by positivity) (hq x)
  have tot : ∑ x, w x = 1 := by unfold w; rw [← mul_sum,inv_mul_cancel₀ pos.ne']
  have cancel (g : X → ℝ) : m * ∑ x, w x * g x = ∑ x, q x * g x := by
    unfold w
    simp_rw [mul_assoc,← mul_sum,mul_inv_cancel_left₀ pos.ne']
  refine ⟨fun s => ∑ x, w x * f x s,
    fun s => sum_nonneg fun x _ => mul_nonneg (hw x) (hf x s),fun s => cancel _,?_⟩
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.pow_arith_mean_le_arith_mean_pow univ w (fun x => ∑ s, f x s)
      (fun x _ => hw x) tot (fun x _ => sum_nonneg fun s _ => hf x s) p) hm) ?_
  exact (cancel _).le

theorem merge_density (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (f : X → S → ℝ)
    (hf : ∀ x s, 0 ≤ f x s) (p : ℕ) (d : X → Y) :
    ∃ u : Y → S → ℝ, (∀ y s, 0 ≤ u y s) ∧
      (∀ (s : S) (g : Y → ℝ), ∑ x, q x * (u (d x) s * g (d x)) =
        ∑ x, q x * (f x s * g (d x))) ∧
      ∑ x, q x * (∑ s, u (d x) s)^p ≤ ∑ x, q x * (∑ s, f x s)^p := by
  let a := fun y x => if d x = y then q x else 0
  have pos (y x) : 0 ≤ a y x := by unfold a; split; exact hq _; exact le_rfl
  choose u hu mean cost using fun y => fiber_mean (a y) (pos y) f hf p
  have dis (g : Y → X → ℝ) :
      ∑ y, ∑ x, a y x * g y x = ∑ x, q x * g (d x) x := by
    rw [sum_comm]
    simp [a]
  refine ⟨u,hu,?_,?_⟩
  · intro s g
    rw [← dis (fun y _ => u y s * g y),← dis (fun y x => f x s * g y)]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul,← mul_assoc,mean]
    simp_rw [sum_mul,mul_assoc]
  · rw [← dis (fun y _ => (∑ s, u y s)^p),← dis (fun _ x => (∑ s, f x s)^p)]
    exact sum_le_sum fun y _ => by rw [← sum_mul]; exact cost y

variable [Fintype R]
theorem path_distribution (d : StreamEdge W R) (q : R → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h : History W R) (t : ℕ) (v : History W R → Y) :
    ∃ m : Y → ℝ, (∀ y, 0 ≤ m y) ∧ ∀ g : Y → ℝ,
      pathEval d q 0 t h (fun l => g (v l)) = ∑ y, m y * g y := by
  refine ⟨fun y => massOf d q 0 t h (fun l => v l = y),
    fun _ => mass_pos _ _ _ _ _ hq _,?_⟩
  intro g
  unfold massOf
  simp_rw [mul_comm _ (g _),← path_scale]
  rw [← path_sum]
  apply congrArg (pathEval d q 0 t h)
  funext l
  simp

/-- Push one fresh row through an arbitrary deterministic merge. -/
theorem path_merge (d : StreamEdge W R) (q : R → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h : History W R) (t : ℕ) (v : History W R → Y)
    (f : Y → R → S → ℝ) (hf : ∀ y x s, 0 ≤ f y x s)
    (p : ℕ) (e : Y → R → Y) :
    ∃ u : Y → S → ℝ, (∀ y s, 0 ≤ u y s) ∧
      (∀ (s : S) (g : Y → ℝ),
        pathEval d q 0 t h (fun l => ∑ x, q x * (u (e (v l) x) s * g (e (v l) x))) =
        pathEval d q 0 t h (fun l => ∑ x, q x * (f (v l) x s * g (e (v l) x)))) ∧
      pathEval d q 0 t h (fun l => ∑ x, q x * (∑ s, u (e (v l) x) s)^p) ≤
        pathEval d q 0 t h (fun l => ∑ x, q x * (∑ s, f (v l) x s)^p) := by
  obtain ⟨m,hm,dist⟩ := path_distribution d q hq h t v
  obtain ⟨u,hu,mean,cost⟩ := merge_density (fun z : Y × R => m z.1 * q z.2)
    (fun z => mul_nonneg (hm _) (hq _)) (fun z => f z.1 z.2)
    (fun _ => hf _ _) p (fun z => e z.1 z.2)
  have eq (g : Y → R → ℝ) :
      pathEval d q 0 t h (fun l => ∑ x, q x * g (v l) x) =
        ∑ z : Y × R, m z.1 * q z.2 * g z.1 z.2 := by
    rw [dist (fun y => ∑ x, q x * g y x),Fintype.sum_prod_type]
    simp_rw [mul_sum,mul_assoc]
  refine ⟨u,hu,?_,?_⟩
  · intro s g
    rw [eq (fun y x => u (e y x) s * g (e y x)),eq (fun y x => f y x s * g (e y x))]
    exact mean s g
  · rw [eq (fun y x => (∑ s, u (e y x) s)^p),eq (fun y x => (∑ s, f y x s)^p)]
    exact cost

end SparseParity

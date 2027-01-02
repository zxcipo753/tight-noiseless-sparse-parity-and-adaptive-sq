module
public import SparseParity.Cells
public import SparseParity.Information
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W : Type} [Fintype W] {n k : ℕ}

def moved (q : W → ℝ) (d : W → Row n → W) (w : W) :=
  ∑ v, q v * cell (d v) fairWeight w

theorem move_integral (q : W → ℝ) (d : W → Row n → W) (g : W → ℝ) :
    ∑ w, moved q d w * g w =
      ∑ v, q v * ∑ a, fairWeight a * g (d v a) := by
  unfold moved
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum,cell_integral]

theorem likelihood_step (q f : W → ℝ) (d : W → Row n → W) (s : Support n k)
    (hq : ∀ v, 0 ≤ q v) (hf : ∀ v, 0 ≤ f v) :
    ∃ u : W → ℝ, (∀ w, 0 ≤ u w) ∧
      (∀ g : W → ℝ, ∑ w, moved q d w * u w * g w =
        ∑ v, q v * f v * ∑ a, trueWeight s a * g (d v a)) ∧
      (∑ w, moved q d w * phi (u w)) ≤ (∑ v, q v * phi (f v)) +
        4 * ∑ v, q v * ∑ w, cell (d v) fairWeight w * (cellBias (d v) s w)^2 := by
  let a := fun w v => q v * cell (d v) fairWeight w
  let b := fun w v => f v * (1+cellBias (d v) s w)
  have ha (w v) : 0 ≤ a w v := mul_nonneg (hq v) (cell_pos _ _ fair_nonneg _)
  have hb (w v) : 0 ≤ b w v := mul_nonneg (hf v) (by linarith [bias_floor (d v) s w])
  choose u hu mean _ using fun w =>
    fiber_mean (a w) (ha w) (fun v (_ : Unit) => b w v) (fun v _ => hb w v) 1
  refine ⟨fun w => u w (),fun w => hu w (),?_,?_⟩
  · intro g
    have e (w) : moved q d w * u w () = ∑ v, q v * f v * cell (d v) (trueWeight s) w := by
      refine (mean w ()).trans ?_
      apply sum_congr rfl
      intro v _
      rw [← cell_law]
      unfold a b
      ring
    simp_rw [e,sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,← mul_sum,cell_integral]
  · refine le_trans (sum_le_sum fun w _ =>
      merge univ (a w) (b w) (u w ()) (fun v _ => ha w v) (fun v _ => hb w v)
        (hu w ()) (mean w ()).symm) ?_
    rw [sum_comm,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have e := row_charge univ (cell (d v) fairWeight) (cellBias (d v) s)
      (f v) (fun w _ => cell_pos _ _ fair_nonneg _) (fun w _ => bias_floor _ _ _)
      (hf v) (bias_center _ _)
    rw [cell_total,fair_total,one_mul] at e
    unfold a b
    simp_rw [mul_assoc (q v),← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left e (hq v)) (le_of_eq ?_)
    ring

theorem likelihood_budget (d : StreamEdge W (Row n)) (h : History W (Row n))
    (r : ℕ) (hr : 0 < r) (T : ℕ) :
    ∃ (q : W → ℝ) (f : Support n k → W → ℝ),
      (∀ v, 0 ≤ q v) ∧ (∀ s v, 0 ≤ f s v) ∧ (∑ v, q v = 1) ∧
      (∀ g : W → ℝ, ∑ v, q v * g v = pathEval d fairWeight 0 T h (fun l => g (l T).1)) ∧
      (∀ s (g : W → ℝ), ∑ v, q v * f s v * g v =
        pathEval d (trueWeight s) 0 T h (fun l => g (l T).1)) ∧
      (∑ s, ∑ v, q v * phi (f s v)) ≤
        4 * T * ((2*r-1)^k * (Fintype.card W:ℝ) ^ (1/(r:ℝ))) := by
  induction T with
  | zero =>
    refine ⟨fun v => if (h 0).1 = v then 1 else 0,fun _ _ => 1,?_⟩
    simp [pathEval,phi]
    intro v; split <;> norm_num
  | succ T ih =>
    obtain ⟨q,f,hq,hf,mq,ref,law,le⟩ := ih
    choose u hu step charge using fun s => likelihood_step q (f s) (d T) s hq (hf s)
    refine ⟨moved q (d T),u,fun _ => sum_nonneg fun v _ =>
      mul_nonneg (hq v) (cell_pos _ _ fair_nonneg _),hu,?_,?_,?_,?_⟩
    · simpa [fair_total,mq] using move_integral q (d T) (fun _ => 1)
    · intro g
      rw [move_integral,ref (fun v => ∑ a, fairWeight a * g (d T v a))]
      simp [pathEval,advance]
    · intro s g
      rw [step s g,law s (fun v => ∑ a, trueWeight s a * g (d T v a))]
      simp [pathEval,advance]
    · let C := (2*(r:ℝ)-1)^k * (Fintype.card W:ℝ) ^ (1/(r:ℝ))
      have b : ∑ s : Support n k, ∑ v, q v *
          ∑ w, cell (d T v) fairWeight w * cellBias (d T v) s w ^ 2 ≤ C := by
        rw [sum_comm]
        have one (v) : ∑ s : Support n k, q v *
            ∑ w, cell (d T v) fairWeight w * cellBias (d T v) s w ^ 2 ≤ q v * C := by
          rw [← mul_sum,sum_comm]
          simp_rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (compression _ r hr) (hq v)
        simpa only [← sum_mul,mq,one_mul] using sum_le_sum (s := univ) fun v _ => one v
      refine le_trans (sum_le_sum fun s _ => charge s) ?_
      rw [sum_add_distrib,← mul_sum,Nat.cast_succ]
      unfold C at b
      linarith

end SparseParity

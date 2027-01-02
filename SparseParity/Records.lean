module
public import SparseParity.Exposure
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k h : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

abbrev Edge (n : ℕ) (Z : Type) := Z → Cube n → Bool → Z

def truthStep (d : Edge n Z) (s : Support n k) (p : Z → ℝ) (w : Z) :=
  ∑ z, p z * planted s (fun x y => if d z x y = w then 1 else 0)

def fairStep (d : Edge n Z) (q : Z → ℝ) (w : Z) :=
  ∑ z, q z * fair (fun x y => if d z x y = w then 1 else 0)

theorem truth_dual (d : Edge n Z) (s : Support n k) (p g : Z → ℝ) :
    ∑ w, truthStep d s p w * g w = ∑ z, p z * planted s (fun x y => g (d z x y)) := by
  unfold truthStep
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold planted
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (d z x (parity s x))]
  · simp [mul_assoc]
  · intro w _ ne; simp [Ne.symm ne]
  · simp

theorem fair_dual (d : Edge n Z) (q g : Z → ℝ) :
    ∑ w, fairStep d q w * g w = ∑ z, q z * fair (fun x y => g (d z x y)) := by
  unfold fairStep
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold fair
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [div_eq_mul_inv,add_mul,mul_add,add_mul,sum_add_distrib]
  rw [sum_eq_single (d z x false),sum_eq_single (d z x true)]
  · simp; ring
  · intro w _ ne; simp [Ne.symm ne]
  · simp
  · intro w _ ne; simp [Ne.symm ne]
  · simp

theorem test_transport (d : Edge n Z) (p p' : Support n k → Z → ℝ) (q : Z → ℝ)
    (clip : ∀ s w, p' s w ≤ truthStep d s (p s) w)
    (g : Support n h → Z → ℝ) (hg : ∀ R z, 0 ≤ g R z) :
    joint p' g ≤ ∑ R, ∑ z, ∑ s ∈ through R k, p s z * planted s (fun x y => g R (d z x y)) ∧
    productLaw k (fairStep d q) g =
      productLaw k q (fun R z => fair (fun x y => g R (d z x y))) := by
  constructor
  · apply sum_le_sum
    intro R _
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro s _
    rw [← truth_dual d s _ (g R)]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (clip s w) (hg _ _)
  · unfold productLaw
    apply sum_congr rfl
    intro R _
    simp_rw [mul_assoc,← mul_sum,fair_dual]

/-- The unnormalized test discrepancy after any sequence of deterministic
merges and removals. Domination is required before each fresh example. -/
theorem record_exposure (hk : h ≤ k) (T : ℕ) (d : ℕ → Edge n Z)
    (p : ℕ → Support n k → Z → ℝ) (q : ℕ → Z → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (start : ∀ s, p 0 s = q 0)
    (hp : ∀ j < T, ∀ s z, 0 ≤ p j s z) (hq : ∀ j < T, ∀ z, 0 ≤ q j z)
    (sub : ∀ j < T, ∀ s, ∑ z, p j s z ≤ 1) (mass : ∀ j < T, ∑ z, q j z = 1)
    (dom : ∀ j < T, ∀ s z, p j s z ≤ C*q j z)
    (step : ∀ j < T, ∀ s w, p (j+1) s w ≤ truthStep (d j) s (p j s) w)
    (refStep : ∀ j < T, q (j+1) = fairStep (d j) (q j))
    (g : Support n h → Z → ℝ) (hg : ∀ R z, g R z ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) :
    4*t*(joint (p T) g - productLaw k (q T) g) ≤
      T*(C*((n.choose k:ℝ)*k.choose h) + t^2*n.choose h) := by
  induction T generalizing g with
  | zero =>
    rw [show p 0 = fun _ => q 0 from funext start, joint_start h hk]
    simp
  | succ T ih =>
    let a := fun R z x y => g R (d T z x y)
    let f := fun R z => fair (a R z)
    have ha (R z x y) : a R z x y ∈ Set.Icc (0:ℝ) 1 := hg _ _
    have prior := ih (fun j h => hp j (by omega)) (fun j h => hq j (by omega))
      (fun j h => sub j (by omega)) (fun j h => mass j (by omega))
      (fun j h => dom j (by omega)) (fun j h => step j (by omega))
      (fun j h => refStep j (by omega)) f (fun R z => fair_range _ (ha R z))
    obtain ⟨e,b⟩ := test_transport (d T) (p T) (p (T+1)) (q T) (step T (Nat.lt_succ_self _)) g
      (fun R z => (hg R z).1)
    have u := fresh_exposure (p T) (q T) (hp T (Nat.lt_succ_self _)) (hq T (Nat.lt_succ_self _))
      (sub T (Nat.lt_succ_self _)) (mass T (Nat.lt_succ_self _)) C t hc (dom T (Nat.lt_succ_self _)) a ha
    have v := (mul_le_mul_of_nonneg_left e (show 0 ≤ 4*t by positivity)).trans u
    rw [refStep T (Nat.lt_succ_self _),b,Nat.cast_succ]
    unfold f a at prior
    unfold a at v
    linarith

end SparseParity

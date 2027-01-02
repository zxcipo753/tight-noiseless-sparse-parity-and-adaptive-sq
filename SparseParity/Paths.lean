module
public import SparseParity.Interval

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity

abbrev StreamEdge (W R : Type) := ℕ → W → R → W
abbrev History (W R : Type) := ℕ → W × R

variable {W R I : Type} [Fintype R]

/-- Time j reads the row stored at position j+1. Position zero has a dummy row. -/
def advance (d : StreamEdge W R) (j : ℕ) (h : History W R) (x : R) : History W R :=
  Function.update h (j+1) (d j (h j).1 x,x)

/-- Fresh independent draws on [a,t), with the past supplied by h. -/
def pathEval (d : StreamEdge W R) (q : R → ℝ) (a : ℕ) :
    ℕ → History W R → (History W R → ℝ) → ℝ
  | 0, h, g => g h
  | t+1, h, g => if a ≤ t then
      pathEval d q a t h (fun l => ∑ x, q x * g (advance d t l x))
    else g h

variable (d : StreamEdge W R) (q : R → ℝ) (a t : ℕ) (h : History W R)

theorem path_same (g : History W R → ℝ) (ht : t ≤ a) :
    pathEval d q a t h g = g h := by
  cases t with
  | zero => rfl
  | succ t => rw [pathEval, ite_eq_right (by omega)]

theorem path_cut (b : ℕ) (hab : a ≤ b) (hbt : b ≤ t) (g : History W R → ℝ) :
    pathEval d q a t h g =
      pathEval d q a b h (fun l => pathEval d q b t l g) := by
  induction t, hbt using Nat.le_induction generalizing g with
  | base => simp_rw [path_same d q b b _ g le_rfl]
  | succ t ht ih =>
    simp only [pathEval, ite_eq_left ht, ite_eq_left (hab.trans ht)]
    exact ih _

theorem path_const (c : ℝ) (mass : ∑ x, q x = 1) :
    pathEval d q a t h (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pathEval, ← sum_mul, mass, ih]

theorem path_scale (c : ℝ) (g : History W R → ℝ) :
    pathEval d q a t h (fun l => c * g l) = c * pathEval d q a t h g := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    rw [pathEval,pathEval]
    split
    · simp_rw [mul_left_comm (q _) c, ← mul_sum]
      exact ih _
    · rfl

theorem path_sum (s : Finset I) (g : I → History W R → ℝ) :
    pathEval d q a t h (fun l => ∑ i ∈ s, g i l) = ∑ i ∈ s, pathEval d q a t h (g i) := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    by_cases e : a ≤ t
    · simp only [pathEval, ite_eq_left e, mul_sum]
      simp_rw [sum_comm (s := (univ : Finset R)) (t := s)]
      exact ih _
    · simp [pathEval,e]

theorem path_mono (hq : ∀ x, 0 ≤ q x) {f g : History W R → ℝ}
    (le : ∀ l, (∀ j ≤ a, l j = h j) → f l ≤ g l) :
    pathEval d q a t h f ≤ pathEval d q a t h g := by
  induction t generalizing f g with
  | zero => exact le h (fun _ _ => rfl)
  | succ t ih =>
    rw [pathEval,pathEval]
    split
    next e =>
      apply ih
      intro l hl
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (le _ fun j hj => by simp [advance,show j ≠ t+1 by omega,hl j hj]) (hq x)
    · exact le h (fun _ _ => rfl)

theorem path_pos (hq : ∀ x, 0 ≤ q x) {g : History W R → ℝ}
    (hg : ∀ l, 0 ≤ g l) : 0 ≤ pathEval d q a t h g := by
  induction t generalizing g with
  | zero => exact hg h
  | succ t ih =>
    rw [pathEval]
    split
    · exact ih (fun _ => sum_nonneg fun x _ => mul_nonneg (hq x) (hg _))
    · exact hg h

theorem path_restart (hat : a ≤ t) (k : History W R) (same : (h a).1 = (k a).1)
    {f g : History W R → ℝ}
    (he : ∀ l m : History W R, (∀ j ≤ a, l j = h j) → (∀ j ≤ a, m j = k j) →
      (∀ j, a ≤ j → j ≤ t → (l j).1 = (m j).1) → f l = g m) :
    pathEval d q a t h f = pathEval d q a t k g := by
  induction t, hat using Nat.le_induction generalizing f g with
  | base =>
    rw [path_same _ _ _ _ _ _ le_rfl,path_same _ _ _ _ _ _ le_rfl]
    exact he h k (fun _ _ => rfl) (fun _ _ => rfl) fun j hj hj' => by
      rw [le_antisymm hj' hj]; exact same
  | succ t ht ih =>
    simp only [pathEval,ite_eq_left ht]
    apply ih
    intro l m hl hm heq
    refine sum_congr rfl fun x _ => congrArg (q x * ·) (he _ _ ?_ ?_ ?_)
    · intro j hj; simp [advance,show j ≠ t+1 by omega,hl j hj]
    · intro j hj; simp [advance,show j ≠ t+1 by omega,hm j hj]
    · intro j hj hj'
      by_cases e : j = t+1
      · simp [e,advance,heq t ht le_rfl]
      · simp [advance,e,heq j hj (by omega)]

def massOf (d : StreamEdge W R) (q : R → ℝ) (a t : ℕ) (h : History W R)
    (E : History W R → Prop) :=
  pathEval d q a t h (fun l => if E l then 1 else 0)

theorem mass_mono (hq : ∀ x, 0 ≤ q x) {E F : History W R → Prop}
    (imp : ∀ l, (∀ j ≤ a, l j = h j) → E l → F l) :
    massOf d q a t h E ≤ massOf d q a t h F := by
  apply path_mono d q a t h hq
  intro l hl
  by_cases e : E l
  · simp [e,imp l hl e]
  · simp [e]; split <;> norm_num

theorem mass_pos (hq : ∀ x, 0 ≤ q x) (E : History W R → Prop) :
    0 ≤ massOf d q a t h E :=
  path_pos d q a t h hq fun l => by split <;> norm_num

end SparseParity

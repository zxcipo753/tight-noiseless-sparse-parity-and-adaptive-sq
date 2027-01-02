module
public import SparseParity.Stopped
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R S : Type} [Fintype R] [Inhabited R]
variable (d : StreamEdge W R) (q p : R → ℝ) (H : ℝ) (h : History W R)

/-- j is the zero-based index of the observed row. Prior to saving a state
the corresponding slot simply copies the current state. -/
def snapshot (i j t : ℕ) (l : History W R) : W × W × R :=
  ((l (min i t)).1,(l (min j t)).1,if j < t then (l (j+1)).2 else default)

omit [Fintype R] in
theorem snapshot_past (i j t : ℕ) : adapted t (snapshot (W := W) (R := R) i j t) := by
  intro l m e
  unfold snapshot
  rw [e _ (min_le_right _ _),e _ (min_le_right _ _)]
  split
  next hj => rw [e _ hj]
  · rfl

def saveNext (i j t : ℕ) (v : W × W × R) (x : R) (w : W) : W × W × R :=
  (if i ≤ t then v.1 else w, if j ≤ t then v.2.1 else w, if j = t then x else v.2.2)

omit [Fintype R] in
theorem snapshot_next (i j t : ℕ) (l : History W R) :
    snapshot i j (t+1) l =
      saveNext i j t (snapshot i j t l) (l (t+1)).2 (l (t+1)).1 := by
  unfold snapshot saveNext
  dsimp only
  have e (a : ℕ) : (l (min a (t+1))).1 = if a ≤ t then (l (min a t)).1 else (l (t+1)).1 := by
    split
    next hle => rw [min_eq_left hle,min_eq_left (by omega : a ≤ t+1)]
    next hgt => rw [min_eq_right (by omega : t+1 ≤ a)]
  rw [e,e]
  rcases lt_trichotomy j t with hj|rfl|hj
  · simp [hj,hj.ne,show j < t+1 by omega]
  · simp
  · simp [hj.ne',not_lt.mpr hj.le,show ¬ j < t+1 by omega]

variable [Fintype W]
theorem saved_view (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hH : 1 ≤ H)
    (ratio : ∀ x, p x ≤ 2*q x) (i j t : ℕ) :
    viewBound d q p H h t (t+1) (2*H^3) (snapshot i j t) := by
  have first (u : ℕ) := view_segment d q p H h hq hp hH (Nat.zero_le u)
    (fun _ _ _ => rfl) (view_start d q p H h)
  have second (u v : ℕ) (hu : u ≤ v) := view_segment d q p H h hq hp hH hu
    (fun _ _ e => by rw [e 0 (Nat.zero_le _)]) (first u)
  intro g hg
  let a := min i t
  have ha : a ≤ t := min_le_right _ _
  by_cases seen : j < t
  · simp only [snapshot,ite_eq_left seen,min_eq_left seen.le]
    by_cases order : a ≤ j
    · have row := view_row d q p H h hq hp ratio (Nat.le_succ (j+1))
        (fun _ _ e => by rw [e 0 (Nat.zero_le _),e a order]) (second a j order)
      have fin := view_segment d q p H h hq hp hH seen
        (fun _ _ e => by rw [e 0 (Nat.zero_le _), e a (by omega),e j (by omega),e (j+1) le_rfl]) row
      rw [show 2*H^3 = H*(2*(H*(H*1))) by ring]
      exact fin (fun z w => g (z.1.1.2,z.1.2.1,z.1.2.2) w) (fun _ _ => hg _ _)
    · have ja : j+1 ≤ a := by omega
      have row := view_row d q p H h hq hp ratio (Nat.le_succ (j+1))
        (fun _ _ e => by rw [e 0 (Nat.zero_le _)]) (first j)
      have mid := view_segment d q p H h hq hp hH ja
        (fun _ _ e => by rw [e 0 (Nat.zero_le _),e j (by omega),e (j+1) le_rfl]) row
      have fin := view_segment d q p H h hq hp hH ha
        (fun _ _ e => by rw [e 0 (Nat.zero_le _),e j (by omega),e (j+1) ja]) mid
      rw [show 2*H^3 = H*(H*(2*(H*1))) by ring]
      exact fin (fun z w => g (z.2,z.1.1.2.1,z.1.1.2.2) w) (fun _ _ => hg _ _)
  · simp only [snapshot,ite_eq_right seen,min_eq_right (not_lt.mp seen)]
    refine le_trans (second a t ha (fun z w => g (z.2,w,default) w) (fun _ _ => hg _ _)) ?_
    apply mul_le_mul_of_nonneg_right _ (path_pos d q 0 t h hq (fun _ => hg _ _))
    nlinarith [mul_nonneg (sq_nonneg H) (show 0 ≤ H-1 by linarith)]

theorem final_view (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hH : 1 ≤ H)
    (ratio : ∀ x, p x ≤ 2*q x) (i j t : ℕ) :
    viewBound d q p H h (t+1) (t+1) (4*H^3) (snapshot i j (t+1)) := by
  have e := view_row d q p H h hq hp ratio le_rfl (snapshot_past i j t)
    (saved_view d q p H h hq hp hH ratio i j t)
  intro g hg
  rw [show 4*H^3 = 2*(2*H^3) by ring]
  simp_rw [snapshot_next i j t]
  exact e (fun z w => g (saveNext i j t z.1 z.2.2 w) w) (fun _ _ => hg _ _)

/-- Probability of successful decoding without a single failed test,
summed over targets before division by the family size. -/
theorem stopped_success [Fintype S] (P : S → R → ℝ) (hq : ∀ x, 0 ≤ q x)
    (mq : ∑ x, q x = 1) (hp : ∀ s x, 0 ≤ P s x) (hH : 1 ≤ H) (t : ℕ) (out : W → S) :
    ∑ s, clipped d q (P s) H h t (t+1) (fun l => if out (l t).1 = s then 1 else 0) ≤ H := by
  refine le_trans (sum_le_sum fun s _ =>
    stopped_test d q (P s) H h hq (hp s) hH 0 t (Nat.zero_le _)
      (fun w => if out w = s then 1 else 0) (fun _ => by split <;> norm_num)) ?_
  rw [← mul_sum,← path_sum]
  simp [path_const d q 0 t h 1 mq]

end SparseParity

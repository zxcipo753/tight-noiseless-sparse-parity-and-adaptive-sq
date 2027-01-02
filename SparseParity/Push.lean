module
public import SparseParity.Observation
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R : Type} [Fintype R] [Inhabited R]
variable (d : StreamEdge W R) (h : History W R) (i j : ℕ)

abbrev RecordState (W R : Type) := (W × W × R) × W

def recordAt (i j t : ℕ) (l : History W R) : RecordState W R := (snapshot i j t l,(l t).1)

def recordEdge (t : ℕ) (v : RecordState W R) (x : R) : RecordState W R :=
  (saveNext i j t v.1 x (d t v.2 x),d t v.2 x)

omit [Fintype R] in
theorem record_update (t : ℕ) (l : History W R) (x : R) :
    recordAt i j (t+1) (advance d t l x) = recordEdge d i j t (recordAt i j t l) x := by
  have eq := snapshot_past (W := W) (R := R) i j t (advance d t l x) l
    (fun a ha => by simp [advance,show a ≠ t+1 by omega])
  unfold recordAt recordEdge
  rw [snapshot_next,eq]
  simp [advance]

def recordLaw (p : R → ℝ) (t : ℕ) (E : History W R → Prop) (z : RecordState W R) :=
  massOf d p 0 t h (fun l => E l ∧ recordAt i j t l = z)

variable [Fintype W]
theorem integrate_record (p : R → ℝ) (t : ℕ) (E : History W R → Prop)
    (g : RecordState W R → ℝ) :
    ∑ z, recordLaw d h i j p t E z * g z =
      pathEval d p 0 t h (fun l => if E l then g (recordAt i j t l) else 0) := by
  unfold recordLaw massOf
  simp_rw [mul_comm _ (g _),← path_scale]
  rw [← path_sum]
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  by_cases e : E l <;> simp [e]

theorem record_push (p : R → ℝ) (t : ℕ) (E : History W R → Prop) (w : RecordState W R) :
    ∑ z, recordLaw d h i j p t E z *
      (∑ x, p x * (if recordEdge d i j t z x = w then 1 else 0)) =
    pathEval d p 0 t h (fun l => ∑ x, p x *
      (if E l ∧ recordAt i j (t+1) (advance d t l x) = w then 1 else 0)) := by
  rw [integrate_record]
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  by_cases e : E l <;> simp [e,record_update]

def rawRecord (p : R → ℝ) (t : ℕ) :=
  recordLaw d h i j p t (fun _ => 0 = (0:ℕ))

def stoppedRecord (q p : R → ℝ) (H : ℝ) (T t : ℕ) :=
  recordLaw d h i j p t (passed d q p H 0 (min (t+1) T))

theorem raw_total (p : R → ℝ) (mp : ∑ x, p x = 1) (t : ℕ) :
    ∑ z, rawRecord d h i j p t z = 1 := by
  simpa [rawRecord,path_const d p 0 t h 1 mp] using
    integrate_record d h i j p t (fun _ => 0 = (0:ℕ)) (fun _ => 1)

theorem raw_push (p : R → ℝ) (t : ℕ) (w : RecordState W R) :
    rawRecord d h i j p (t+1) w = ∑ z, rawRecord d h i j p t z *
      (∑ x, p x * (if recordEdge d i j t z x = w then 1 else 0)) := by
  unfold rawRecord
  rw [record_push]
  unfold recordLaw massOf
  rw [pathEval,ite_eq_left (Nat.zero_le t)]
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  apply sum_congr rfl
  intro x _
  by_cases e : recordAt i j (t+1) (advance d t l x) = w <;> simp [e]

theorem stopped_push (q p : R → ℝ) (hp : ∀ x, 0 ≤ p x) (H : ℝ) (T t : ℕ)
    (ht : t < T) (w : RecordState W R) :
    stoppedRecord d h i j q p H T (t+1) w ≤ ∑ z, stoppedRecord d h i j q p H T t z *
      (∑ x, p x * (if recordEdge d i j t z x = w then 1 else 0)) := by
  unfold stoppedRecord
  rw [record_push,min_eq_left (show t+1 ≤ T from ht)]
  unfold recordLaw massOf
  rw [pathEval,ite_eq_left (Nat.zero_le t)]
  apply path_mono d p 0 t h hp
  intro l _
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x)
  split
  next e =>
    have ok := pass_past d q p H t (advance d t l x) l
      (fun a ha => by simp [advance,show a ≠ t+1 by omega])
      (pass_part d q p H le_rfl (le_min (by omega) ht) e.1)
    simp [ok,e.2]
  · split <;> norm_num

omit [Fintype W] in
theorem record_dom (q p : R → ℝ) (H C : ℝ) (T t : ℕ)
    (bound : viewBound d q p H h t (min (t+1) T) C (snapshot i j t)) (z : RecordState W R) :
    stoppedRecord d h i j q p H T t z ≤ C * rawRecord d h i j q t z := by
  have e := bound (fun v w => if (v,w) = z then 1 else 0) (fun _ _ => by split <;> norm_num)
  unfold stoppedRecord rawRecord recordLaw massOf
  unfold clipped at e
  simp only [recordAt,true_and]
  refine le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_))
  · apply congrArg (pathEval _ _ _ _ _)
    funext l
    by_cases e : passed d q p H 0 (min (t+1) T) l <;> simp [e]
  · congr 1

end SparseParity

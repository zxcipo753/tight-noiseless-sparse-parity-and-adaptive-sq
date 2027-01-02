module
public import SparseParity.CubeRows
public import SparseParity.Push
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W : Type} [Fintype W] {n k r : ℕ}
variable (d : StreamEdge W (Row n)) (h : History W (Row n))

def sparseCost (n k r m : ℕ) (H : ℝ) (t : ℕ) :=
  4*H^3 * (∑ a ∈ range r, (m.choose a:ℝ)) +
    ((n-r).choose (k-r):ℝ)*m.choose r +
    t/2 * Real.sqrt (2*H^3*((n.choose k:ℝ)*k.choose r)*n.choose r)

theorem sparse_budget (rk : r ≤ k) (kn : k ≤ n) (m : ℕ) (H : ℝ) (hh : 1 ≤ H) (t : ℕ) :
    eraseBudget d fairWeight h trueWeight H (@inSpan n k m) (t+1) (sparseCost n k r m H (t+1)) := by
  intro i _ j _ action
  let T := t+1
  let p := fun u (s : Support n k) => stoppedRecord d h i j fairWeight (trueWeight s) H T u
  let q := rawRecord d h i j fairWeight
  let e := fun u (z : RecordState W (Row n)) x y => recordEdge d i j u z (x,y)
  let L := fun z : RecordState W (Row n) => (action z.1 z.2).val
  have pos : 0 < H := by linarith
  have result : erasedMass (p T) L ≤ sparseCost n k r m H T := by
    refine record_deletion rk kn T m e p q (2*H^3) (4*H^3) (by positivity) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ L (fun z => (action z.1 z.2).property)
    · intro s
      funext z
      have ok : passed d fairWeight (trueWeight s) H 0 (min (0+1) T) h :=
        fun a b _ ab hb => by omega
      simp [p,q,stoppedRecord,rawRecord,recordLaw,massOf,pathEval,ok]
    · exact fun _ _ s _ => mass_pos _ _ _ _ _ (true_nonneg s) _
    · exact fun _ _ _ => mass_pos _ _ _ _ _ fair_nonneg _
    · intro u _ s
      refine le_trans ?_ (raw_total d h i j (trueWeight s) (true_total s) u).le
      exact sum_le_sum fun _ _ => mass_mono _ _ _ _ _ (true_nonneg s) (fun _ _ a => ⟨rfl,a.2⟩)
    · exact fun u _ => raw_total d h i j fairWeight (fair_total n) u
    · intro u hu s z
      apply record_dom
      rw [min_eq_left (show u+1 ≤ T from hu)]
      exact saved_view d fairWeight (trueWeight s) H h fair_nonneg (true_nonneg s)
        hh (true_le s) i j u
    · intro s z
      apply record_dom
      rw [min_eq_right (Nat.le_succ T)]
      exact final_view d fairWeight (trueWeight s) H h fair_nonneg (true_nonneg s)
        hh (true_le s) i j t
    · intro u hu s w
      refine (stopped_push d h i j fairWeight (trueWeight s) (true_nonneg s) H T u hu w).trans
        (le_of_eq ?_)
      apply sum_congr rfl
      intro z _
      rw [row_true]; apply congrArg (_ * ·); apply congrArg (planted s); funext x y; by_cases a : e u z x y = w <;> simp [e] at a <;> simp [e,a]
    · intro u _
      funext w
      unfold q
      rw [raw_push]
      apply sum_congr rfl
      intro z _
      rw [row_fair]; apply congrArg (_ * ·); apply congrArg fair; funext x y; by_cases a : e u z x y = w <;> simp [e] at a <;> simp [e,a]
  refine le_trans (le_of_eq ?_) result
  unfold erasedMass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have eq := integrate_record d h i j (trueWeight s) T
    (passed d fairWeight (trueWeight s) H 0 T) (fun z => if s.val ∈ binarySpan (L z) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  unfold p stoppedRecord
  rw [min_eq_right (Nat.le_succ T),eq]
  unfold massOf
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  by_cases ok : passed d fairWeight (trueWeight s) H 0 (t+1) l <;>
    by_cases mem : s.val ∈ binarySpan (action (snapshot i j (t+1) l) (l (t+1)).1).val <;>
    simp [ok,inSpan,L,recordAt,mem,T]

/-- Finite sparse parity interval inequality. No record law, likelihood,
stopping rule, deletion space or policy is an input. -/
theorem sparse_interval (rk : r ≤ k) (kn : k ≤ n) (m : ℕ) (H : ℝ) (hh : 1 ≤ H)
    (T : ℕ) (out : W → Support n k) :
    ∑ s, massOf d (trueWeight s) 0 T h (fun l => out (l T).1 = s) ≤
      H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        ((n.choose k:ℝ) * intervalFactor 1 H (Fintype.card W) (j+1) m +
          ((j+1:ℕ):ℝ)*sparseCost n k r m H (j+1)) := by
  let : Nonempty (Deletion n k m) := ⟨⟨[],Nat.zero_le _⟩⟩
  rw [← support_card]
  exact interval_bound d fairWeight h parityRatio (@inSpan n k m) m 1 H fair_nonneg
    (fair_total n) (fun s a => (ratio_range s a).1) true_total zero_le_one hh
    (sparse_row_moment n k m) T out (sparseCost n k r m H)
    (fun j _ => sparse_budget d h rk kn m H hh j)

end SparseParity

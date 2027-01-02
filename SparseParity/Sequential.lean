module
public import SparseParity.Covering
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k a r : ℕ}

/-- At block i the active state is i. A mismatch advances it to i+1.
An earlier accepted answer has a smaller index and stays fixed. -/
def serial (e : Fin (a+1) ≃ Support n k) (r : ℕ) :
    Program n k a r (Fin (a+1)) :=
  (0,fun i _ w x y =>
    if w = i.castSucc ∧ parity (e w) x ≠ y then i.succ else w,fun _ => id,e)

variable (e : Fin (a+1) ≃ Support n k) (x : Sample n a r) (s : Support n k)

theorem serial_block (w : Fin (a+1)) (i : Fin a) :
    runBlock (serial e r) x (labels s x) w i =
      if w = i.castSucc ∧ ∃ j, parity (e w) (x i j) ≠ parity s (x i j) then i.succ else w := by
  let bad := fun (v : Fin (a+1)) j => parity (e v) (x i j) ≠ parity s (x i j)
  let step := fun v j => if v = i.castSucc ∧ bad v j then i.succ else v
  have aux (l : List (Fin r)) (v : Fin (a+1)) :
      l.foldl step v = if v = i.castSucc ∧ ∃ j ∈ l, bad v j then i.succ else v := by
    induction l generalizing v with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons,ih]
      by_cases h : v = i.castSucc ∧ bad v j
      · have ne : i.succ ≠ i.castSucc := by have : i.succ.val = i.val+1 := rfl; have : i.castSucc.val = i.val := rfl; omega
        have k : ∃ t ∈ j::l, bad v t := ⟨j,by simp,h.2⟩
        simp only [step,ite_eq_left h,ne,false_and,↓reduceIte,ite_eq_left (And.intro h.1 k)]
      · simp only [step,ite_eq_right h,List.mem_cons]
        split <;> split <;> grind
  change (List.finRange r).foldl step w = _
  rw [aux]
  simp [bad]

theorem serial_correct (safe : x ∉ falseUnion (fun i => {e i.castSucc}) s r) :
    predict (serial e r) x s = s := by
  let u := e.symm s
  let step := runBlock (serial e r) x (labels s x)
  let z := leaf (serial e r) x (labels s x)
  have ub (l : List (Fin a)) (w : Fin (a+1)) (hw : w ≤ u) : l.foldl step w ≤ u := by
    induction l generalizing w with
    | nil => exact hw
    | cons i l ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      rw [serial_block]
      split
      · rename_i h
        obtain ⟨eq,j,hj⟩ := h
        have ne : w ≠ u := by rintro rfl; simp [u] at hj
        have e1 : i.succ.val = i.val+1 := rfl
        have e2 : i.castSucc.val = i.val := rfl
        omega
      · exact hw
  have hz : z ≤ u := ub _ 0 (Fin.zero_le _)
  have eq : z = u := by
    by_contra ne
    let i : Fin a := ⟨z.val,by omega⟩
    have hi : i.castSucc = z := rfl
    have bad : ∃ j, parity (e z) (x i j) ≠ parity s (x i j) := by
      by_contra! h
      apply safe
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
        ⟨e z,by simp [hi],?_⟩⟩
      have nt : s ≠ e z := fun he => ne (by simp [u,he])
      rw [falseMatch,ite_eq_right nt]
      exact mem_filter.mpr ⟨mem_univ _,fun j => by rw [parity_sign,parity_sign,h]⟩
    have avoid (l : List (Fin a)) (w : Fin (a+1)) (hw : w ≠ z)
        (hl : ∀ j ∈ l, i < j) : l.foldl step w ≠ z := by
      induction l generalizing w with
      | nil => exact hw
      | cons j l ih =>
        apply ih (step w j) _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        have hj := hl j (by simp)
        unfold step
        rw [serial_block]
        have e1 : j.succ.val = j.val+1 := rfl
        split
        · intro he
          have e2 : j.succ.val = z.val := congrArg Fin.val he
          have e3 : i.val = z.val := rfl
          omega
        · exact hw
    obtain ⟨l,d,hld⟩ := List.append_of_mem (List.mem_finRange i)
    have sorted : (List.finRange a).Pairwise (· < ·) := List.pairwise_lt_finRange _
    rw [hld] at sorted
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    have skip (w) : step w i ≠ z := by
      unfold step
      rw [serial_block]
      split
      · have e1 : i.succ.val = z.val+1 := rfl; omega
      · rename_i h
        rintro rfl
        exact h ⟨hi.symm,bad⟩
    have contra : (List.finRange a).foldl step 0 ≠ z := by
      rw [hld,List.foldl_append,List.foldl_cons]
      exact avoid d _ (skip _) later
    exact contra rfl
  change e z = s
  rw [eq,Equiv.apply_symm_apply]

theorem serial_success (r : ℕ) :
    1 - (a:ℝ) / 2^r ≤ identify (serial e r) s := by
  apply failure_to_success
  have h := false_bound (fun i : Fin a => {e i.castSucc}) s r
  simp only [card_singleton,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro y hy
  exact Classical.byContradiction fun hn => (mem_filter.mp hy).2 (serial_correct e y s hn)

theorem smallest_width (n k a r : ℕ) (size : n.choose k = a+1) (accuracy : 3*a ≤ 2^r) :
    ∃ P : Program n k a r (Fin (a+1)), ∀ s, 2/3 ≤ identify P s := by
  let e : Fin (a+1) ≃ Support n k := Fintype.equivOfCardEq (by rw [Fintype.card_fin,support_card,size])
  refine ⟨serial e r, fun s => le_trans ?_ (serial_success e s r)⟩
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [show (3:ℝ)*a ≤ 2^r by exact_mod_cast accuracy]

end SparseParity

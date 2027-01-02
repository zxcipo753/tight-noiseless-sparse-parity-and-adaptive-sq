module
public import SparseParity.IntervalBound
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity

variable {W R S A : Type} [Fintype R] [Inhabited R]
variable (d : StreamEdge W R) (q : R → ℝ) (h : History W R)

theorem first_failure (p : R → ℝ) (hp : ∀ x, 0 ≤ p x) (mp : ∑ x, p x = 1)
    (H : ℝ) (T : ℕ) (ok : History W R → Prop) :
    massOf d p 0 T h ok ≤
      massOf d p 0 T h (fun l => passed d q p H 0 (T+1) l ∧ ok l) +
        ∑ j ∈ range T, ∑ i ∈ range (j+1), massOf d p 0 (j+1) h
          (fun l => passed d q p H 0 (j+1) l ∧ listed d q p H (j+1) i (l i).1 (l (j+1)).1) := by
  let bad := fun (l : History W R) t => ∃ i < t, listed d q p H t i (l i).1 (l t).1
  let E := fun j l => passed d q p H 0 (j+1) l ∧ bad l (j+1)
  refine le_trans (mass_cover d p h hp T (range T) ok _ E ?_) (add_le_add_right ?_ _)
  · intro l hl
    by_cases e : passed d q p H 0 (T+1) l
    · exact Or.inl ⟨e,hl⟩
    unfold passed at e
    push Not at e
    obtain ⟨i,t,_,hi,ht,b⟩ := e
    have ex : ∃ j, bad l j := ⟨t,i,hi,b⟩
    have low : Nat.find ex ≤ t := Nat.find_min' ex ⟨i,hi,b⟩
    have fail := Nat.find_spec ex
    have pos : 0 < Nat.find ex := by obtain ⟨a,ha,_⟩ := fail; omega
    refine Or.inr ⟨Nat.find ex - 1,mem_range.mpr (by omega),?_⟩
    unfold E
    rw [Nat.sub_add_cancel pos]
    exact ⟨fun a b _ ab hb hit => Nat.find_min ex hb ⟨a,ab,hit⟩,fail⟩
  · apply sum_le_sum
    intro j hj
    let F := fun i (l : History W R) => passed d q p H 0 (j+1) l ∧
      listed d q p H (j+1) i (l i).1 (l (j+1)).1
    have cover := mass_cover d p h hp T (range (j+1)) (E j) (fun _ => False) F (by
      rintro l ⟨ok',i,hi,hb⟩; exact Or.inr ⟨i,mem_range.mpr hi,ok',hb⟩)
    have z : massOf d p 0 T h (fun _ => False) = 0 := by
      simpa [massOf] using path_const d p 0 T h 0 mp
    rw [z,zero_add] at cover
    exact cover.trans (sum_le_sum fun i hi => failure_prefix d q h p hp mp H i (j+1) T
      (mem_range.mp hi) (mem_range.mp hj))

variable [Fintype S] [Fintype W]
/-- Equation (9) in counts, i.e. multiplied by the number of concepts.
The parameter n denotes p-1 and B t is N times the deletion probability cap. -/
theorem interval_bound [Nonempty A] (D : S → R → ℝ) (erase : A → S → Prop)
    (n : ℕ) (G H : ℝ) (hq : ∀ x, 0 ≤ q x) (mq : ∑ x, q x = 1)
    (hd : ∀ s x, 0 ≤ D s x) (mp : ∀ s, ∑ x, q x * D s x = 1)
    (hg : 0 ≤ G) (hh : 1 ≤ H) (moment : rowMoment q D erase (n+1) G)
    (T : ℕ) (out : W → S) (B : ℕ → ℝ) :
    let P := fun s x => q x * D s x
    (∀ j < T, eraseBudget d q h P H erase (j+1) (B (j+1))) →
    ∑ s, massOf d (P s) 0 T h (fun l => out (l T).1 = s) ≤
      H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        (Fintype.card S * intervalFactor G H (Fintype.card W) (j+1) n + ((j+1:ℕ):ℝ)*B (j+1)) := by
  intro P budget
  have hp (s x) : 0 ≤ P s x := mul_nonneg (hq x) (hd s x)
  refine le_trans (sum_le_sum fun s _ =>
    first_failure d q h (P s) (hp s) (mp s) H T (fun l => out (l T).1 = s)) ?_
  rw [sum_add_distrib]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (stopped_success d q H h P hq mq hp hh T out)
    apply sum_congr rfl
    intro s _
    unfold massOf clipped
    apply congrArg (pathEval _ _ _ _ _)
    funext l
    by_cases e : passed d q (P s) H 0 (T+1) l <;> simp [e]
  · rw [sum_comm]
    apply sum_le_sum
    intro j hj
    rw [sum_comm]
    have e := sum_le_sum (s := range (j+1)) (fun i hi =>
      listed_bound d q h D erase n G H hq mq hd mp hg (by linarith) moment
        i (j+1) (mem_range.mp hi) (B (j+1)) (budget j (mem_range.mp hj)))
    rw [sum_const,card_range,nsmul_eq_mul] at e
    exact e

end SparseParity

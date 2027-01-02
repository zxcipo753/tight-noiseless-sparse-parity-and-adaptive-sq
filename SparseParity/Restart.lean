module
public import SparseParity.Paths

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R S : Type} [Fintype R] [Inhabited R]
variable (d : StreamEdge W R) (q p : R → ℝ) (H : ℝ)

def seed (R : Type) [Inhabited R] (u : W) : History W R := fun _ => (u,default)

def transitionMass (a t : ℕ) (u w : W) :=
  massOf d q a t (seed R u) (fun h => (h t).1 = w)

/-- All shorter end times are available before forming this list. -/
def listed (t a : ℕ) (u w : W) : Prop :=
  H * transitionMass d q a t u w <
    massOf d p a t (seed R u) (fun h => (h t).1 = w ∧
      ∀ i j, a ≤ i → i < j → j < t → ¬ listed j i (h i).1 (h j).1)
termination_by t

/-- Tests with right endpoint strictly below b. -/
def passed (a b : ℕ) (h : History W R) : Prop :=
  ∀ i j, a ≤ i → i < j → j < b → ¬ listed d q p H j i (h i).1 (h j).1

def beforeMass (a t : ℕ) (u w : W) :=
  massOf d p a t (seed R u) (fun h => (h t).1 = w ∧ passed d q p H a t h)

theorem test_rule (a t : ℕ) (u w : W) :
    listed d q p H t a u w ↔ H * transitionMass d q a t u w < beforeMass d q p H a t u w := by
  rw [listed]; rfl

theorem pass_part {a b i j : ℕ} {h : History W R} (ha : a ≤ i) (hb : j ≤ b)
    (ok : passed d q p H a b h) : passed d q p H i j h :=
  fun _ _ l r e => ok _ _ (ha.trans l) r (e.trans_le hb)

theorem transition_restart (a t : ℕ) (hat : a ≤ t) (h : History W R) (w : W) :
    massOf d q a t h (fun l => (l t).1 = w) = transitionMass d q a t (h a).1 w := by
  apply path_restart d q a t h hat (seed R (h a).1) rfl
  intro l m _ _ e
  simp only [e t hat le_rfl]

/-- Equation (4) for arbitrary incoming histories, including unreachable states. -/
theorem stopped_endpoint (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hH : 1 ≤ H)
    (a t : ℕ) (hat : a ≤ t) (h : History W R) (w : W) :
    massOf d p a t h (fun l => (l t).1 = w ∧ passed d q p H a (t+1) l) ≤
      H * massOf d q a t h (fun l => (l t).1 = w) := by
  rcases hat.eq_or_lt with rfl|lt
  · unfold massOf
    rw [path_same _ _ _ _ _ _ le_rfl,path_same _ _ _ _ _ _ le_rfl]
    split
    next e => simp [e.1,hH]
    · split <;> simp ; linarith
  rw [transition_restart d q a t lt.le h w]
  by_cases bad : listed d q p H t a (h a).1 w
  · refine le_trans ?_ (mul_nonneg (by linarith : 0 ≤ H)
      (mass_pos d q a t (seed R (h a).1) hq (fun l => (l t).1 = w)))
    have z := path_scale d p a t h 0 (fun _ => 1)
    simp only [zero_mul] at z
    refine le_trans ?_ z.le
    apply path_mono d p a t h hp
    intro l hl
    split
    next e =>
      have ne := e.2 a t le_rfl lt (by omega)
      rw [hl a le_rfl,e.1] at ne
      exact (ne bad).elim
    · exact le_rfl
  refine le_trans ?_ (le_of_not_gt (mt (test_rule d q p H a t _ w).mpr bad))
  refine (mass_mono d p a t h hp (F := fun l => (l t).1 = w ∧ passed d q p H a t l)
    (fun _ _ e => ⟨e.1,pass_part d q p H le_rfl (by omega) e.2⟩)).trans (le_of_eq ?_)
  apply path_restart d p a t h lt.le (seed R (h a).1) rfl
  intro l m _ _ e
  have iff : passed d q p H a t l ↔ passed d q p H a t m := by
    constructor
    · intro ok i j hi ij jt
      rw [← e i hi (by omega),← e j (by omega) jt.le]
      exact ok i j hi ij jt
    · intro ok i j hi ij jt
      rw [e i hi (by omega),e j (by omega) jt.le]
      exact ok i j hi ij jt
  simp only [iff,e t lt.le le_rfl]
  split <;> rfl

variable [Fintype W]

omit [Inhabited R] in
theorem endpoint_total (a t : ℕ) (h : History W R) (mass : ∑ x, q x = 1) :
    ∑ w : W, massOf d q a t h (fun l => (l t).1 = w) = 1 := by
  unfold massOf
  rw [← path_sum d q a t h univ (fun w l => if (l t).1 = w then 1 else 0)]
  simpa using path_const d q a t h 1 mass

theorem before_total (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1) (a t : ℕ) (u : W) :
    ∑ w, beforeMass d q p H a t u w ≤ 1 := by
  rw [← endpoint_total d p a t (seed R u) mass]
  exact sum_le_sum fun w _ => mass_mono d p a t _ hp (fun _ _ e => e.1)

omit [Fintype W] in
theorem joint_endpoints (a t : ℕ) (hat : a ≤ t) (h : History W R) (u w : W) :
    massOf d q 0 t h (fun l => (l a).1 = u ∧ (l t).1 = w) =
      massOf d q 0 a h (fun l => (l a).1 = u) * transitionMass d q a t u w := by
  unfold massOf
  rw [path_cut d q 0 t h a (Nat.zero_le _) hat,mul_comm,← path_scale]
  apply congrArg (pathEval d q 0 a h)
  funext l
  by_cases e : (l a).1 = u
  · rw [ite_eq_left e,mul_one,← e,← transition_restart d q a t hat l w]
    apply path_restart d q a t l hat l rfl
    intro m n hm _ eq
    simp [hm a le_rfl,eq t hat le_rfl]
  · rw [ite_eq_right e,mul_zero]
    have z := path_scale d q a t l 0 (fun _ => 1)
    simp only [zero_mul] at z
    refine Eq.trans ?_ z
    apply path_restart d q a t l hat l rfl
    intro m n hm _ _
    simp [hm a le_rfl,e]

/-- Equation (5) multiplied by H N. -/
theorem joint_list_charge [Fintype S] (P : S → R → ℝ) (hq : ∀ x, 0 ≤ q x)
    (mq : ∑ x, q x = 1) (hp : ∀ s x, 0 ≤ P s x) (mp : ∀ s, ∑ x, P s x = 1)
    (a t : ℕ) (hat : a ≤ t) (h : History W R) :
    H * (∑ u : W, ∑ w : W, massOf d q 0 t h (fun l => (l a).1 = u ∧ (l t).1 = w) *
      (#{s | listed d q (P s) H t a u w} : ℝ)) ≤ Fintype.card S := by
  let r := fun u => massOf d q 0 a h (fun l => (l a).1 = u)
  have total : ∑ u, r u * (Fintype.card S : ℝ) = Fintype.card S := by
    rw [← sum_mul,show ∑ u, r u = 1 from endpoint_total d q 0 a h mq,one_mul]
  refine le_trans ?_ total.le
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  have b := list_charge (univ : Finset S) univ H (transitionMass d q a t u)
    (fun s => beforeMass d q (P s) H a t u)
    (fun s w => mass_pos d (P s) a t _ (hp s) _)
    (fun s _ => before_total d q (P s) H (hp s) (mp s) a t u)
  rw [card_univ] at b
  simp_rw [joint_endpoints d q a t hat h,test_rule,mul_assoc,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (mass_pos d q 0 a h hq _)

end SparseParity

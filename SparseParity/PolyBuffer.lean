module
public import SparseParity.PolyDistance
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {n d r : ℕ}

abbrev Tape (n r : ℕ) := Fin r → PolyRow n

def writeRow (n r : ℕ) : StreamEdge (Tape n r) (PolyRow n) :=
  fun t z x => if ht : t < r then Function.update z ⟨t,ht⟩ x else z

def compatible (f : Coeff n d) (t : ℕ) (z : Tape n r) :=
  ∀ j : Fin r, j.val < t → polyLabel f (z j).1 = (z j).2

def readTape (n d r : ℕ) (z : Tape n r) :=
  if h : ∃ f : Coeff n d, compatible f r z then Classical.choose h else ∅

theorem compatible_next (f : Coeff n d) (z : Tape n r) (x : PolyRow n) (t : ℕ) (ht : t < r) :
    compatible f (t+1) (writeRow n r t z x) ↔
      compatible f t z ∧ polyLabel f x.1 = x.2 := by
  simp only [writeRow,dite_eq_left ht]
  constructor
  · intro h
    constructor
    · intro j hj
      have ne : j ≠ ⟨t,ht⟩ := fun e => hj.ne (congrArg Fin.val e)
      simpa only [Function.update_of_ne ne] using h j (by omega)
    · simpa using h ⟨t,ht⟩ (by simp)
  · rintro ⟨h,a⟩ j hj
    by_cases e : j = ⟨t,ht⟩
    · simp [e,a]
    · rw [Function.update_of_ne e]
      exact h j (by have := mt (@Fin.ext _ j ⟨t,ht⟩) e; simp at this; omega)

def agree (f g : Coeff n d) :=
  ∑ a, polyWeight f a * (if polyLabel g a.1 = a.2 then 1 else 0)

theorem agreement_power (f g : Coeff n d) (z : Tape n r) (t : ℕ) (ht : t ≤ r) :
    massOf (writeRow n r) (polyWeight f) 0 t (seed _ z) (fun l => compatible g t (l t).1)
      = agree f g ^ t := by
  induction t with
  | zero =>
    have e : compatible g 0 z := fun j hj => by omega
    simp [massOf,pathEval,seed,e]
  | succ t ih =>
    rw [pow_succ',← ih (by omega)]
    unfold massOf
    rw [pathEval,ite_eq_left (Nat.zero_le t),← path_scale]
    apply congrArg (pathEval _ _ _ _ _)
    funext l
    have u (x) : (advance (writeRow n r) t l x (t+1)).1 = writeRow n r t (l t).1 x := by
      simp [advance]
    simp only [u,compatible_next g _ _ t ht]
    by_cases e : compatible g t (l t).1
    · simp only [e,true_and,ite_true,mul_one]
      unfold agree
      apply sum_congr rfl
      intro x _
      by_cases a : polyLabel g x.1 = x.2 <;> simp [a]
    · simp [e]

theorem tape_success (f : Coeff n d) (z : Tape n r) :
    1 ≤ massOf (writeRow n r) (polyWeight f) 0 r (seed _ z)
      (fun l => readTape n d r (l r).1 = f) +
      (2:ℝ)^dimPoly n d * exp (-(1/(2:ℝ)^d))^r := by
  let E := fun (g : Coeff n d) (l : History (Tape n r) (PolyRow n)) => compatible g r (l r).1
  have pos (x) : 0 ≤ polyWeight f x := mul_nonneg (by unfold polyFair; positivity) (poly_range _ _).1
  have cover := mass_cover (writeRow n r) (polyWeight f) (seed _ z) pos r (univ.erase f)
    (E f) (fun l => readTape n d r (l r).1 = f) E (by
      intro l ok
      by_cases hit : readTape n d r (l r).1 = f
      · exact Or.inl hit
      · refine Or.inr ⟨_,mem_erase.mpr ⟨hit,mem_univ _⟩,?_⟩
        have e : ∃ g : Coeff n d, compatible g r (l r).1 := ⟨f,ok⟩
        unfold E readTape
        rw [dite_eq_left e]
        exact Classical.choose_spec e)
  have eq : agree f f = 1 := by
    unfold agree
    rw [poly_planted]
    simp [polyLabel,Mask,Fintype.card_finset]
  have cert : massOf (writeRow n r) (polyWeight f) 0 r (seed _ z) (E f) = 1 := by
    exact (agreement_power f f z r le_rfl).trans (by rw [eq,one_pow])
  rw [cert] at cover
  refine cover.trans (add_le_add_right ?_ _)
  have one (g) (hg : g ∈ univ.erase f) :
      massOf (writeRow n r) (polyWeight f) 0 r (seed _ z) (E g) ≤ exp (-(1/(2:ℝ)^d))^r := by
    refine (agreement_power f g z r le_rfl).le.trans (pow_le_pow_left₀ ?_
      (poly_collision f g (mem_erase.mp hg).1.symm) r)
    exact sum_nonneg fun x _ => mul_nonneg (pos _) (by split <;> norm_num)
  refine (sum_le_sum one).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := card_le_univ (univ.erase f)
  rw [polynomial_count] at h
  exact_mod_cast h

theorem polynomial_buffer (n d : ℕ) :
    let D := dimPoly n d
    let r := 2^d*(D+2)
    Fintype.card (Tape n r) = 2^(r*(n+1)) ∧
      ∀ f : Coeff n d, 3/4 ≤ massOf (writeRow n r) (polyWeight f) 0 r (seed _ default)
        (fun l => readTape n d r (l r).1 = f) := by
  intro D r
  constructor
  · simp only [Tape,PolyRow,Mask,Fintype.card_fun,Fintype.card_prod,Fintype.card_finset,
      Fintype.card_fin,Fintype.card_bool,← pow_succ,← pow_mul,Nat.mul_comm r]
  intro f
  have e : exp (-(1/(2:ℝ)^d))^r = (exp 1 ^ (D+2))⁻¹ := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_neg]
    unfold r
    push_cast
    field_simp
  have bound : (2:ℝ)^D * exp (-(1/(2:ℝ)^d))^r ≤ 1/4 := by
    rw [e,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact le_trans (by rw [pow_add]; norm_num : (2:ℝ)^D * 4 ≤ 2^(D+2))
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _)
  have a := tape_success (r := r) f default
  unfold D at bound
  linarith

end SparseParity

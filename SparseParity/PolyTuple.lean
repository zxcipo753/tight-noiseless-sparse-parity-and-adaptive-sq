module
public import SparseParity.PolynomialBias
@[expose] public section
noncomputable section
open Finset Real
open scoped symmDiff Classical
namespace SparseParity
variable {n d : ℕ}

abbrev PolyRow (n : ℕ) := Mask n × Bool
def polyFair (_ : PolyRow n) := 1 / (((2:ℕ):ℝ)^n * ((2:ℕ):ℝ))
def labelSign (b : Bool) : ℝ := if b then -1 else 1
def polyRatio (f : Coeff n d) (a : PolyRow n) := 1 + labelSign a.2 * signEval f a.1
def polyWeight (f : Coeff n d) (a : PolyRow n) := polyFair a * polyRatio f a

theorem label_abs (b : Bool) : |labelSign b| = 1 := by cases b <;> norm_num [labelSign]

theorem poly_range (f : Coeff n d) (a : PolyRow n) : polyRatio f a ∈ Set.Icc (0:ℝ) 2 := by
  have e : |labelSign a.2 * signEval f a.1| = 1 := by rw [abs_mul,label_abs,sign_abs,one_mul]
  obtain ⟨l,r⟩ := abs_le.mp e.le
  unfold polyRatio
  exact ⟨by linarith,by linarith⟩

theorem poly_total (n : ℕ) : ∑ a : PolyRow n, polyFair a = 1 := by
  simp [polyFair,PolyRow,Mask,Fintype.card_finset,Nat.cast_ofNat]
  field_simp

theorem poly_planted (f : Coeff n d) (g : PolyRow n → ℝ) :
    ∑ a, polyWeight f a * g a =
      (∑ x, g (x,decide (signEval f x = -1))) / (2:ℝ)^n := by
  rw [Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  have e := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign_abs f x)
  rcases e with e|e <;> simp [polyWeight,polyFair,polyRatio,labelSign,e,show (1:ℝ) ≠ -1 by norm_num] <;> ring

theorem planted_total (f : Coeff n d) : ∑ a, polyWeight f a = 1 := by
  simpa [Mask,Fintype.card_finset] using poly_planted f (fun _ => 1)

def polySpan : List (Coeff n d) → Finset (Coeff n d)
  | [] => {∅}
  | f::l => polySpan l ∪ (polySpan l).image (fun g => f ∆ g)

def forbidden (h : ℕ) (l : List (Coeff n d)) :=
  (polySpan l).biUnion fun g => (exceptional n d h).image (fun u => u ∆ g)

theorem forbidden_size (h : ℕ) (l : List (Coeff n d)) :
    (forbidden h l).card ≤ 2^l.length * (exceptional n d h).card := by
  have bound : (polySpan l).card ≤ 2^l.length := by
    induction l with
    | nil => simp [polySpan]
    | cons f l ih =>
      rw [polySpan,List.length_cons,pow_succ,mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add ih (card_image_le.trans ih))
  refine card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bound

def polyNext (h : ℕ) (l : List (Coeff n d)) := (forbidden h l)ᶜ
def admissible (h : ℕ) : List (Coeff n d) → Prop
  | [] => 0 = (0:ℕ)
  | f::l => f ∈ polyNext h l ∧ admissible h l

def twist (b : Bool) (l : List (Coeff n d)) (g : Coeff n d) :=
  (∑ x, signEval g x * density polyRatio l (x,b)) / (2:ℝ)^n

theorem twist_step (b : Bool) (l : List (Coeff n d)) (g f : Coeff n d) :
    twist b (f::l) g = twist b l g + labelSign b * twist b l (g ∆ f) := by
  unfold twist
  simp_rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [density,List.map_cons,List.prod_cons,polyRatio,eval_add]
  ring

theorem twist_bound (b : Bool) (l : List (Coeff n d)) (g : Coeff n d) (h : ℕ)
    (off : ∀ u ∈ polySpan l, g ∆ u ∉ exceptional n d h) :
    |twist b l g| ≤ 2^l.length / (2:ℝ)^h := by
  induction l generalizing g with
  | nil =>
    have e := off ∅ (by simp [polySpan])
    simp only [exceptional,mem_filter,mem_univ,true_and,show g ∆ ∅ = g from symmDiff_bot g,not_lt] at e
    simp only [twist,density,List.map_nil,List.prod_nil,mul_one,List.length_nil,pow_zero]
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact e
  | cons f l ih =>
    rw [twist_step,List.length_cons,pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,label_abs,one_mul]
    have a := ih g (fun u hu => off u (by rw [polySpan]; exact mem_union_left _ hu))
    have c := ih (g ∆ f) (fun u hu => by
      rw [symmDiff_assoc]
      exact off _ (by rw [polySpan]; exact mem_union_right _ (mem_image_of_mem _ hu)))
    rw [mul_two,add_div]; exact add_le_add a c

theorem tuple_poly (l : List (Coeff n d)) (h : ℕ) (ok : admissible h l) (b : Bool) :
    twist b l ∅ ≤ 1 + 2^l.length/(2:ℝ)^h := by
  induction l with
  | nil =>
    simp [twist,signEval,density,Mask,Fintype.card_finset]
  | cons f l ih =>
    rw [admissible] at ok
    have off (u) (hu : u ∈ polySpan l) : f ∆ u ∉ exceptional n d h := by
      intro e
      exact mem_compl.mp ok.1 (mem_biUnion.mpr ⟨u,hu,
        mem_image.mpr ⟨_,e,symmDiff_symmDiff_cancel_right u f⟩⟩)
    have e := twist_bound b l f h off
    have v := le_abs_self (labelSign b * twist b l f)
    rw [abs_mul,label_abs,one_mul] at v
    rw [twist_step,List.length_cons,pow_succ]
    rw [show (∅ : Coeff n d) ∆ f = f from bot_symmDiff f,mul_two,add_div]
    linarith [ih ok.2]

end SparseParity

module
public import SparseParity.Logarithmic
public import Mathlib.Combinatorics.SetFamily.Shatter
@[expose] public section
noncomputable section
open Finset Real
open scoped symmDiff Classical
namespace SparseParity
variable {n d : ℕ} {I : Type}

abbrev Monomial (n d : ℕ) := {s : Mask n // s.card ≤ d}
abbrev Coeff (n d : ℕ) := Finset (Monomial n d)
def dimPoly (n d : ℕ) := ∑ i ∈ range (d+1), n.choose i

theorem monomial_count (n d : ℕ) : Fintype.card (Monomial n d) = dimPoly n d := by
  have e : Fintype.card (Monomial n d) =
      ∑ i ∈ range (d+1), #{s : Mask n | s.card = i} := by
    rw [Fintype.card_subtype]
    have eq : univ.filter (fun s : Mask n => s.card ≤ d) =
        (range (d+1)).biUnion (fun i => univ.filter (fun s : Mask n => s.card = i)) := by
      ext s; simp
    rw [eq,card_biUnion]
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [e]
  apply sum_congr rfl
  intro i _
  rw [show univ.filter (fun s : Mask n => s.card = i) = univ.powersetCard i by ext; simp]
  simp

theorem polynomial_count (n d : ℕ) :
    Fintype.card (Coeff n d) = 2^dimPoly n d := by
  rw [Fintype.card_finset,monomial_count]

def signEval (f : Coeff n d) (x : Mask n) :=
  ∏ s ∈ f, if s.val ⊆ x then (-1:ℝ) else 1

theorem sign_square (f : Coeff n d) (x : Mask n) : signEval f x ^ 2 = 1 := by
  unfold signEval
  rw [← prod_pow]
  exact prod_eq_one fun _ _ => by split <;> norm_num

theorem sign_abs (f : Coeff n d) (x : Mask n) : |signEval f x| = 1 := by
  nlinarith [sq_abs (signEval f x),sign_square f x,abs_nonneg (signEval f x)]

theorem signed_difference [DecidableEq I] (s t : Finset I) (b : I → ℝ) (hb : ∀ i, b i ^ 2 = 1) :
    (∏ i ∈ s ∆ t, b i) = (∏ i ∈ s, b i) * ∏ i ∈ t, b i := by
  have e : (∏ i ∈ s ∩ t, b i)^2 = 1 := by rw [← prod_pow]; exact prod_eq_one fun i _ => hb i
  have u : s ∆ t ∪ s ∩ t = s ∪ t := by
    ext i; simp only [mem_union,mem_symmDiff,mem_inter]; tauto
  have dis : Disjoint (s ∆ t) (s ∩ t) := by
    apply disjoint_left.mpr
    intro i
    simp only [mem_symmDiff,mem_inter]; tauto
  have p : (∏ x ∈ s ∪ t, b x) * ∏ x ∈ s ∩ t, b x = (∏ x ∈ s, b x) * ∏ x ∈ t, b x := prod_union_inter
  rw [← u,prod_union dis,mul_assoc,← sq,e,mul_one] at p
  exact p

theorem eval_add (f g : Coeff n d) (x : Mask n) :
    signEval (f ∆ g) x = signEval f x * signEval g x :=
  signed_difference f g _ (fun _ => by split <;> norm_num)

def polyBias (f : Coeff n d) :=
  (∑ x, signEval f x) / ((2:ℕ):ℝ)^n

theorem mask_split (A : Mask n) (g : Mask n → ℝ) :
    ∑ x, g x = ∑ u ∈ A.powerset, ∑ v ∈ Aᶜ.powerset, g (u ∪ v) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · intro _ _; exact mem_univ _
  · intro z hz w hw eq
    have aux (a : Mask n × Mask n) (ha : a ∈ A.powerset ×ˢ Aᶜ.powerset) :
        ((a.1 ∪ a.2) ∩ A,(a.1 ∪ a.2) ∩ Aᶜ) = a := by
      obtain ⟨b,c⟩ := mem_product.mp ha
      have l := mem_powerset.mp b
      have r := mem_powerset.mp c
      apply Prod.ext <;> ext i <;> simp only [mem_inter,mem_union,mem_compl] <;>
        have h1 : i ∈ a.1 → i ∈ A := fun e => l e
      all_goals have h2 : i ∈ a.2 → i ∉ A := fun e => mem_compl.mp (r e)
      all_goals tauto
    calc
      z = _ := (aux z hz).symm
      _ = w := by rw [eq,aux w hw]
  · intro x _
    refine ⟨(x ∩ A,x ∩ Aᶜ),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    ext i; simp; tauto
  · intro _ _; rfl

/-- When j is in the second part, multiply every monomial by x_j. -/
def raisePoly (j : Fin n) (s : Monomial n d) : Monomial n (d+1) :=
  ⟨insert j s.val,(card_insert_le _ _).trans (Nat.succ_le_succ s.property)⟩

theorem raise_eval (A : Mask n) (j : Fin n) (hj : j ∉ A) (f : Coeff n d)
    (hf : ∀ s ∈ f, s.val ⊆ A) (x y : Mask n) (hx : x ⊆ A) (hy : y ⊆ Aᶜ) :
    signEval (f.image (raisePoly j)) (x ∪ y) =
      if j ∈ y then signEval f x else 1 := by
  have inj : Set.InjOn (@raisePoly n d j) ↑f := by
    intro s hs t ht e
    have eu := congrArg Subtype.val e
    change insert j s.val = insert j t.val at eu
    have a : j ∉ s.val := fun h => hj (hf s hs h)
    have b : j ∉ t.val := fun h => hj (hf t ht h)
    exact Subtype.ext (by simpa [a,b] using congrArg (fun u => erase u j) eu)
  unfold signEval
  rw [prod_image inj]
  have a : j ∉ x := fun h => hj (hx h)
  have eq (s) (hs : s ∈ f) : s.val ⊆ x ∪ y ↔ s.val ⊆ x := by
    refine ⟨fun b i hi => (mem_union.mp (b hi)).resolve_right (fun h =>
      mem_compl.mp (hy h) (hf s hs hi)),fun b => b.trans subset_union_left⟩
  split
  next e =>
    apply prod_congr rfl
    intro s hs
    simp [raisePoly,insert_subset_iff,eq s hs,e]
  next e =>
    apply prod_eq_one
    intro s _
    simp [raisePoly,insert_subset_iff,e,a]

end SparseParity

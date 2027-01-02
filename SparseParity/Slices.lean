module
public import SparseParity.Shattering
@[expose] public section
noncomputable section
open Finset Real
open scoped symmDiff Classical
namespace SparseParity
variable {n d : ℕ}

def sliceSum (A : Mask n) (f : Coeff n d) (x : Mask n) :=
  ∑ v ∈ Aᶜ.powerset, signEval f (x ∪ v)

def sliceEnergy (A : Mask n) (f : Coeff n d) :=
  ∑ x ∈ A.powerset, sliceSum A f x ^ 2

def invariantWeight (A : Mask n) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ) :=
  ∀ (g : Coeff n d), (∀ s ∈ g, s.val ⊆ A) → (∀ u ∈ S, signEval g u = 1) →
    ∀ j ∉ A, ∀ f, w (f ∆ g.image (raisePoly j)) = w f

theorem invariant_step (A : Mask n) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ)
    (inv : invariantWeight A S w) (x : Mask n) (hx : x ⊆ A) :
    invariantWeight A (insert x S) (fun f => w f * sliceSum A f x ^ 2) := by
  intro g hg one j hj f
  dsimp only
  rw [inv g hg (fun u hu => one u (mem_insert_of_mem hu)) j hj f]
  have eq : sliceSum A (f ∆ g.image (raisePoly j)) x = sliceSum A f x := by
    apply sum_congr rfl
    intro y hy
    rw [eval_add,raise_eval A j hj g hg x y hx (mem_powerset.mp hy),
      one x (mem_insert_self _ _)]
    simp
  rw [eq]

theorem slice_cancel (A : Mask n) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ)
    (inv : invariantWeight A S w) (x : Mask n) (hx : x ⊆ A)
    (fresh : x ∉ dependentInputs d A S) (u v : Mask n)
    (hu : u ⊆ Aᶜ) (hv : v ⊆ Aᶜ) (ne : u ≠ v) :
    ∑ f, w f * signEval f (x ∪ u) * signEval f (x ∪ v) = 0 := by
  have ex : ¬ ∀ g : Coeff n d, (∀ s ∈ g, s.val ⊆ A) →
      (∀ z ∈ S, signEval g z = 1) → signEval g x = 1 :=
    fun bad => fresh (mem_filter.mpr ⟨mem_powerset.mpr hx,bad⟩)
  push Not at ex
  obtain ⟨g,hg,one,ng⟩ := ex
  have neg : signEval g x = -1 := by
    have e := sign_square g x
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (show (signEval g x-1)*(signEval g x+1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr ng))
  obtain ⟨j,hj⟩ : ∃ j, ¬ (j ∈ u ↔ j ∈ v) := by
    by_contra! e
    exact ne (Finset.ext e)
  have ja : j ∉ A := by
    intro a
    exact hj (iff_of_false (fun b => mem_compl.mp (hu b) a) (fun b => mem_compl.mp (hv b) a))
  let shift := fun f : Coeff n (d+1) => f ∆ g.image (raisePoly j)
  have flip : Function.Involutive shift := fun _ => symmDiff_symmDiff_cancel_right _ _
  let b := fun f => w f * signEval f (x ∪ u) * signEval f (x ∪ v)
  have changeSign (f) : -b f = b (shift f) := by
    unfold b shift
    rw [inv g hg one j ja f,eval_add,eval_add,raise_eval A j ja g hg x u hx hu,
      raise_eval A j ja g hg x v hx hv,neg]
    by_cases a : j ∈ u <;> by_cases c : j ∈ v <;> simp_all only [ite_true,ite_false] <;>
      first | tauto | ring
  have e := Fintype.sum_equiv flip.toPerm (fun f => -b f) b changeSign
  rw [sum_neg_distrib] at e
  change ∑ f, b f = 0
  linarith

theorem slice_diagonal (A : Mask n) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ)
    (inv : invariantWeight A S w) (x : Mask n) (hx : x ⊆ A)
    (fresh : x ∉ dependentInputs d A S) :
    ∑ f, w f * sliceSum A f x ^ 2 = (Aᶜ.powerset.card:ℝ) * ∑ f, w f := by
  unfold sliceSum
  simp_rw [sq,← mul_assoc,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [← mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm,sum_eq_single u]
  · apply sum_congr rfl
    intro f _
    rw [mul_assoc,← sq,sign_square,mul_one]
  · intro v hv ne
    exact slice_cancel A S w inv x hx fresh v u (mem_powerset.mp hv) (mem_powerset.mp hu) ne
  · exact fun a => (a hu).elim

theorem slice_upper (A : Mask n) (f : Coeff n d) (x : Mask n) :
    sliceSum A f x ^ 2 ≤ (Aᶜ.powerset.card:ℝ)^2 := by
  have b : |sliceSum A f x| ≤ (Aᶜ.powerset.card:ℝ) := by
    unfold sliceSum
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [sign_abs]
  nlinarith [sq_abs (sliceSum A f x),abs_nonneg (sliceSum A f x)]

def energyRate (A : Mask n) (h : ℕ) :=
  (A.powerset.card:ℝ)*Aᶜ.powerset.card + 2^(11*h)*(Aᶜ.powerset.card:ℝ)^2

theorem slice_average (A : Mask n) (S : Finset (Mask n)) (w : Coeff n (d+1) → ℝ)
    (hw : ∀ f, 0 ≤ w f) (inv : invariantWeight A S w)
    (h : ℕ) (hp : 0 < h) (hl : 128*h ≤ n) (hu : n ≤ 256*h) (rank : S.card < h.choose d) :
    ∑ x ∈ A.powerset, ∑ f, w f * sliceSum A f x ^ 2 ≤ energyRate A h * ∑ f, w f := by
  let V : ℝ := Aᶜ.powerset.card
  let W := ∑ f, w f
  let B := dependentInputs d A S
  have size : (B.card:ℝ) ≤ 2^(11*h) := by
    exact_mod_cast (dependent_count d h A S rank).trans (small_shadow n h hp hl hu)
  have wp : 0 ≤ W := sum_nonneg fun f _ => hw f
  have vp : 0 ≤ V := by unfold V; positivity
  have one (x) (hx : x ∈ A.powerset) : ∑ f, w f * sliceSum A f x ^ 2 ≤
      V * W + (if x ∈ B then V^2*W else 0) := by
    by_cases e : x ∈ B
    · rw [ite_eq_left e]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      unfold W
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (slice_upper _ _ _) (hw f)
    · rw [ite_eq_right e,add_zero,slice_diagonal A S w inv x (mem_powerset.mp hx) e]
  refine (sum_le_sum one).trans ?_
  have eq : A.powerset.filter (fun x => x ∈ B) = B :=
    (filter_mem_eq_inter).trans (inter_eq_right.mpr (filter_subset _ _))
  rw [sum_add_distrib,sum_const,← sum_filter,eq,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change _ ≤ ((A.powerset.card:ℝ)*V + 2^(11*h)*V^2)*W
  linarith [mul_le_mul_of_nonneg_right size (show 0 ≤ V^2*W by positivity)]

end SparseParity

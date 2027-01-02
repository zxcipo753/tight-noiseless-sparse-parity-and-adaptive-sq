module
public import SparseParity.Covering
public import SparseParity.Design
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k h : ℕ} {Z : Type} [Fintype Z]

def cubeLaw (_x : Cube n) : ℝ := 1 / (2:ℝ)^n

theorem cube_total (n : ℕ) : ∑ x : Cube n, cubeLaw x = 1 := by
  simp [cubeLaw,Cube]

theorem cube_orth (s t : Support n k) (ne : s ≠ t) :
    corr cubeLaw (walsh s.val) (walsh t.val) = 0 := by
  unfold corr cubeLaw
  simp_rw [mul_assoc,← mul_sum,walsh_orthogonal s.val t.val (fun eq => ne (Subtype.ext eq)),mul_zero]

theorem cube_unit (s : Support n k) :
    corr cubeLaw (walsh s.val) (walsh s.val) = 1 := by
  unfold corr
  simp_rw [mul_assoc,← sq,walsh_sign,mul_one]
  exact cube_total n

def fair (g : Cube n → Bool → ℝ) :=
  ∑ x, cubeLaw x * ((g x false + g x true)/2)

def planted (s : Support n k) (g : Cube n → Bool → ℝ) :=
  ∑ x, cubeLaw x * g x (parity s x)

def bias (g : Cube n → Bool → ℝ) (s : Support n k) :=
  corr cubeLaw (fun x => g x false - g x true) (walsh s.val)

theorem bit_split (s : Support n k) (g : Cube n → Bool → ℝ) :
    2 * (planted s g - fair g) = bias g s := by
  unfold bias planted fair corr
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [parity_sign]
  cases parity s x <;> simp <;> ring

theorem exposure_cell (g : Cube n → Bool → ℝ) (hg : ∀ x y, g x y ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Support n k)) (p : Support n k → ℝ) (q C t : ℝ)
    (hq : 0 ≤ q) (hp : ∀ s, 0 ≤ p s) (dom : ∀ s, p s ≤ C*q) :
    4*t*(∑ s ∈ S, p s * planted s g) ≤
      4*t*(∑ s ∈ S, p s * fair g) + C*(∑ s ∈ S, p s) + t^2*q := by
  have energy : ∑ s ∈ S, (bias g s)^2 ≤ 1 :=
    sq_energy cubeLaw (fun _ => by unfold cubeLaw; positivity) (cube_total n)
      (fun s : Support n k => walsh s.val) S (fun s _ => cube_unit s)
      (fun s _ u _ => cube_orth s u) (fun x => g x false - g x true)
      (fun x => abs_le.mpr ⟨by linarith [(hg x false).1,(hg x true).2],
        by linarith [(hg x false).2,(hg x true).1]⟩)
  have localBound (s) :
      4*t*(p s * planted s g) ≤ 4*t*(p s * fair g) + C*p s + t^2*q*(bias g s)^2 := by
    rcases hq.eq_or_lt with h|h
    · have e : p s = 0 := by have k := dom s; rw [← h,mul_zero] at k; exact le_antisymm k (hp s)
      simp [e,← h]
    apply le_of_mul_le_mul_left _ h
    have eq := congrArg (fun z => 2*t*q*p s*z) (bit_split s g)
    linarith [sq_nonneg (t*q*bias g s - p s),mul_le_mul_of_nonneg_left (dom s) (hp s)]
  have e := sum_le_sum (s := S) (fun s _ => localBound s)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at e
  exact e.trans (add_le_add_right (mul_le_of_le_one_right (by positivity) energy) _)

def through (R : Support n h) (k : ℕ) := univ.filter fun s : Support n k => R.val ⊆ s.val

theorem swap_subsets (n k h : ℕ) (g : Support n h → Support n k → ℝ) :
    ∑ R, ∑ s ∈ through R k, g R s = ∑ s, ∑ R ∈ inside s h, g R s := by
  unfold through inside
  simp_rw [sum_filter]
  rw [sum_comm]

def joint (p : Support n k → Z → ℝ) (g : Support n h → Z → ℝ) :=
  ∑ R, ∑ z, ∑ s ∈ through R k, p s z * g R z

def productLaw (k : ℕ) (q : Z → ℝ) (g : Support n h → Z → ℝ) :=
  ∑ R, ∑ z, (((n-h).choose (k-h):ℝ)*q z)*g R z

theorem joint_swap (p : Support n k → Z → ℝ) (g : Support n h → Z → ℝ) :
    joint p g = ∑ s, ∑ z, p s z * ∑ R ∈ inside s h, g R z := by
  unfold joint
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [swap_subsets n k h (fun R s => p s z * g R z)]
  simp_rw [mul_sum]

theorem joint_total (h : ℕ) (p : Support n k → Z → ℝ) (sub : ∀ s, ∑ z, p s z ≤ 1) :
    joint p (fun (_ : Support n h) _ => 1) ≤ (n.choose k : ℝ)*k.choose h := by
  rw [joint_swap]
  simp only [sum_const,nsmul_eq_mul,inside_card,mul_one,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [support_card] using sum_le_sum (s := univ) (fun s _ => sub s)

theorem joint_start (h : ℕ) (hk : h ≤ k) (q : Z → ℝ) (g : Support n h → Z → ℝ) :
    joint (fun (_ : Support n k) => q) g = productLaw k q g := by
  unfold joint productLaw through
  simp_rw [sum_const,nsmul_eq_mul,through_count _ k hk,mul_assoc]

theorem fair_range (g : Cube n → Bool → ℝ) (hg : ∀ x y, g x y ∈ Set.Icc (0:ℝ) 1) :
    fair g ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (by unfold cubeLaw; positivity)
      (by linarith [(hg x false).1,(hg x true).1])
  · apply le_trans _ (cube_total n).le
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (by unfold cubeLaw; positivity)
      (by linarith [(hg x false).2,(hg x true).2])

theorem fresh_exposure (p : Support n k → Z → ℝ) (q : Z → ℝ)
    (hp : ∀ s z, 0 ≤ p s z) (hq : ∀ z, 0 ≤ q z)
    (sub : ∀ s, ∑ z, p s z ≤ 1) (mass : ∑ z, q z = 1)
    (C t : ℝ) (hc : 0 ≤ C) (dom : ∀ s z, p s z ≤ C*q z)
    (g : Support n h → Z → Cube n → Bool → ℝ)
    (hg : ∀ R z x y, g R z x y ∈ Set.Icc (0:ℝ) 1) :
    4*t*(∑ R, ∑ z, ∑ s ∈ through R k, p s z * planted s (g R z)) ≤
      4*t*joint p (fun R z => fair (g R z)) + C*((n.choose k:ℝ)*k.choose h) +
      t^2*n.choose h := by
  have e := sum_le_sum (s := univ) fun R _ => sum_le_sum (s := univ) fun z _ =>
    exposure_cell (g R z) (hg R z) (through R k) (fun s => p s z) (q z) C t
      (hq z) (fun s => hp s z) (fun s => dom s z)
  simp only [sum_add_distrib,← mul_sum,mass,mul_one,sum_const,card_univ,support_card,
    nsmul_eq_mul] at e
  have a := mul_le_mul_of_nonneg_left (joint_total h p sub) hc
  unfold joint at a ⊢
  simp only [mul_one] at a
  linarith

end SparseParity

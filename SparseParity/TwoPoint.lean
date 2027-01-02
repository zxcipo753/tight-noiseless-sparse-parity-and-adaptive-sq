module
public import SparseParity.CubeRows
@[expose] public section
noncomputable section
open Finset
namespace SparseParity

theorem even_choose (r j : ℕ) (hj : j ≤ r) :
    (2*r).choose (2*j) ≤ r.choose j * (2*r-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (by omega)
    have e : (2*r).choose (2*(j+1)) * ((j+1)*(2*j+1)) =
        (2*r).choose (2*j) * ((r-j)*(2*r-(2*j+1))) := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      calc
        _ = (2*r).choose (2*j+1+1) * (2*j+1+1) * (2*j+1) := by ring
        _ = (2*r).choose (2*j+1) * (2*j+1) * (2*r-(2*j+1)) := by
          rw [Nat.choose_succ_right_eq]; ring
        _ = _ := by rw [Nat.choose_succ_right_eq,show 2*r-2*j = 2*(r-j) by omega]; ring
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (j+1)*(2*j+1))
    rw [e]
    calc
      _ ≤ r.choose j * (2*r-1)^j * ((r-j)*((2*r-1)*(2*j+1))) := by
        exact Nat.mul_le_mul h (Nat.mul_le_mul_left _ ((show 2*r-(2*j+1) ≤ 2*r-1 by omega).trans
          (Nat.le_mul_of_pos_right _ (by omega))))
      _ = r.choose j * (r-j) * ((2*r-1)^(j+1)*(2*j+1)) := by ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

theorem two_point (r : ℕ) (hr : 0 < r) (a b : ℝ) :
    ((a+b)^(2*r)+(a-b)^(2*r))/2 ≤ (a^2 + (2*r-1)*b^2)^r := by
  let f := fun j => (b^j * a^(2*r-j) * ((2*r).choose j : ℝ) +
    (-b)^j * a^(2*r-j) * ((2*r).choose j : ℝ))/2
  have expand : ((a+b)^(2*r)+(a-b)^(2*r))/2 = ∑ j ∈ range (2*r+1), f j := by
    rw [add_comm a b,sub_eq_add_neg,add_comm a (-b),add_pow,add_pow,← sum_add_distrib,div_eq_mul_inv,sum_mul]
    simp only [f,div_eq_mul_inv]
  let s := (range (r+1)).image (fun i => 2*i)
  have sub : s ⊆ range (2*r+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp only [mem_range] at hi ⊢
    omega
  have eq : ∑ j ∈ s, f j = ∑ j ∈ range (2*r+1), f j := by
    apply sum_subset sub
    intro j hj ne
    have odd : Odd j := by
      rw [Nat.odd_iff]
      by_contra h
      apply ne
      rw [mem_range] at hj
      exact mem_image.mpr ⟨j/2,mem_range.mpr (by omega),by omega⟩
    unfold f
    rw [odd.neg_pow]
    ring
  rw [expand,← eq,add_comm (a^2),add_pow]
  unfold s
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
  apply sum_le_sum
  intro i hi
  have le : i ≤ r := by simp only [mem_range] at hi; omega
  have k : ((2*r).choose (2*i):ℝ) ≤ (r.choose i:ℝ) * (2*r-1)^i := by
    have c : (↑((2*r).choose (2*i)) : ℝ) ≤ (r.choose i:ℝ) * (↑(2*r-1:ℕ):ℝ)^i := by
      exact_mod_cast even_choose r i le
    rw [Nat.cast_sub (by omega : 1 ≤ 2*r)] at c
    push_cast at c
    exact c
  unfold f
  rw [show 2*r-2*i = 2*(r-i) by omega,pow_mul,pow_mul,pow_mul,neg_sq,mul_pow]
  linarith [mul_le_mul_of_nonneg_left k
    (show 0 ≤ (b^2)^i * (a^2)^(r-i) by positivity)]

theorem moment_add {X : Type} [Fintype X] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (r : ℕ) (hr : 0 < r) (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ma : ∑ x, q x * a x ^ r ≤ A^r) (mb : ∑ x, q x * b x ^ r ≤ B^r) :
    ∑ x, q x * (a x + b x)^r ≤ (A+B)^r := by
  have vanish (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (m : ∑ x, q x * f x ^ r ≤ 0^r)
      (x : X) (pos : q x ≠ 0) : f x = 0 := by
    rw [zero_pow hr.ne'] at m
    have e := (single_le_sum (f := fun x => q x * f x ^ r)
      (fun i _ => mul_nonneg (hq i) (pow_nonneg (hf i) _)) (mem_univ x)).trans m
    exact le_antisymm (le_of_not_gt fun h =>
      (mul_pos ((hq x).lt_of_ne (Ne.symm pos)) (pow_pos h r)).not_ge e) (hf x)
  rcases hA.eq_or_lt with e|ap
  · rw [← e,zero_add]
    rw [← e] at ma
    refine le_trans (le_of_eq ?_) mb
    apply sum_congr rfl
    intro x _
    by_cases p : q x = 0
    · simp [p]
    · simp [vanish a ha ma x p]
  rcases hB.eq_or_lt with e|bp
  · rw [← e,add_zero]
    rw [← e] at mb
    refine le_trans (le_of_eq ?_) ma
    apply sum_congr rfl
    intro x _
    by_cases p : q x = 0
    · simp [p]
    · simp [vanish b hb mb x p]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let w := fun i : Bool => if i then B else A
  let f := fun x (i : Bool) => if i then b x / B else a x / A
  have loc (x) : (a x+b x)^(n+1) ≤
      (A+B)^n * (A*(a x/A)^(n+1) + B*(b x/B)^(n+1)) := by
    have h := weighted_power w (f x) (by intro i; cases i <;> simp [w,hA,hB])
      (by intro i; cases i <;> simp [f,div_nonneg (ha x) hA,div_nonneg (hb x) hB]) n
    simpa [w,f,mul_div_cancel₀ _ ap.ne',mul_div_cancel₀ _ bp.ne',add_comm] using h
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (loc x) (hq x)) ?_
  simp_rw [mul_left_comm (q _) ((A+B)^n),← mul_sum,mul_add,mul_left_comm (q _) A,
    mul_left_comm (q _) B,sum_add_distrib,← mul_sum,div_pow,div_eq_mul_inv,← mul_assoc (q _),← sum_mul,← div_eq_mul_inv]
  rw [pow_succ (A+B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_of_le_one_right hA ((div_le_one (by positivity)).mpr ma))
    (mul_le_of_le_one_right hB ((div_le_one (by positivity)).mpr mb))

end SparseParity

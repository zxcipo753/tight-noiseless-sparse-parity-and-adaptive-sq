module
public import SparseParity.FirstFailure
public import SparseParity.Projection
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {n k : ℕ}
abbrev Row (n : ℕ) := Cube n × Bool
def fairWeight (a : Row n) := cubeLaw a.1 / 2
def parityRatio (s : Support n k) (a : Row n) := rowRatio a.2 s a.1
def trueWeight (s : Support n k) (a : Row n) := fairWeight a * parityRatio s a

theorem fair_nonneg (a : Row n) : 0 ≤ fairWeight a := by
  unfold fairWeight cubeLaw; positivity

theorem ratio_range (s : Support n k) (a : Row n) : parityRatio s a ∈ Set.Icc (0:ℝ) 2 := by
  unfold parityRatio; rw [ratio_exact]; split <;> simp

theorem true_nonneg (s : Support n k) (a : Row n) : 0 ≤ trueWeight s a :=
  mul_nonneg (fair_nonneg _) (ratio_range _ _).1

theorem true_le (s : Support n k) (a : Row n) : trueWeight s a ≤ 2*fairWeight a := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ratio_range _ _).2 (fair_nonneg _)

theorem row_fair (g : Row n → ℝ) :
    ∑ a, fairWeight a * g a = fair (fun x y => g (x,y)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp [fairWeight]; ring

theorem row_true (s : Support n k) (g : Row n → ℝ) :
    ∑ a, trueWeight s a * g a = planted s (fun x y => g (x,y)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool,trueWeight,fairWeight,parityRatio,ratio_exact]
  cases parity s x <;> simp

theorem fair_total (n : ℕ) : ∑ a : Row n, fairWeight a = 1 := by
  simpa [fair,cube_total] using row_fair (fun _ : Row n => 1)

theorem true_total (s : Support n k) : ∑ a, trueWeight s a = 1 := by
  simpa [planted,cube_total] using row_true s (fun _ => 1)

abbrev Deletion (n k m : ℕ) := {l : List (Support n k) // l.length ≤ m}

def inSpan {m : ℕ} (l : Deletion n k m) (s : Support n k) :=
  s.val ∈ binarySpan l.val

theorem sparse_row_moment (n k m : ℕ) :
    rowMoment fairWeight parityRatio (@inSpan n k m) (m+1) 1 := by
  intro f hf
  choose L valid _best le using fun y => sparse_moment (m+1) (by omega) y f hf
  refine ⟨fun a => ⟨L a.2 a.1,Nat.le_of_lt_succ (valid _ _)⟩,?_⟩
  have e (a : Row n) :
      (∑ s, if inSpan (m := m) ⟨L a.2 a.1,Nat.le_of_lt_succ (valid _ _)⟩ s then 0
        else f s * parityRatio s a) = residualMass a.2 f a.1 (L a.2 a.1) := by
    unfold residualMass outside
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases e : s.val ∈ binarySpan (L a.2 a.1) <;> simp [inSpan,parityRatio,e]
  simp_rw [e]
  rw [Fintype.sum_prod_type,sum_comm]
  have b (y : Bool) : ∑ x : Cube n, fairWeight (x,y) * residualMass y f x (L y x)^(m+1) ≤
      (∑ s, f s)^(m+1)/2 := by
    unfold fairWeight cubeLaw
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (le y) (by positivity)) ?_
    field_simp
    exact le_rfl
  rw [Fintype.sum_bool]
  linarith [b true,b false]

end SparseParity

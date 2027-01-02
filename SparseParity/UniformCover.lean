module
public import SparseParity.Scale
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity
variable {n k M : ℕ}

theorem block_choice (hk : 0 < k) (kn : k ≤ n) (large : 4 ≤ bits (n.choose k))
    (lo : 32*k*bits (n.choose k) ≤ M) (hi : (M:ℝ) ≤ n*bits (n.choose k)) :
    ∃ b : ℕ, k ≤ b ∧ b ≤ n ∧
      n.choose k + 2^(rowCount (n.choose k)*(b+1)) ≤ 2^M ∧
      (n.choose k:ℝ)/b.choose k ≤ (256*n*bits (n.choose k)/M:ℝ)^k := by
  let N := n.choose k
  let L := bits N
  have hn : 0 < N := Nat.choose_pos kn
  have hL : 4 ≤ L := large
  have pos : 0 < L := by linarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have mem : 32*L ≤ M := by nlinarith [show 32*k*L ≤ M from lo]
  have pm : (0:ℝ) < M := by linarith
  let b := ⌊(M:ℝ)/(32*L)⌋₊
  have kb : k ≤ b := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
    (by linarith [show 32*k*L ≤ M from lo]))
  have high : (b:ℝ)*(32*L) ≤ M := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have low : (M:ℝ) < (b+1)*(32*L) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have bn : b ≤ n := by
    have e : (b:ℝ)*L ≤ n*L := by nlinarith [show (M:ℝ) ≤ n*L from hi]
    exact_mod_cast le_of_mul_le_mul_right e pos
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (hk.trans_le kb)
  have m1 : 1 ≤ M := by exact_mod_cast pm
  refine ⟨b,kb,bn,?_,?_⟩
  · have w : N ≤ 2^(M-1) := (bits_width N _ hn).mp (by
      rw [Nat.cast_sub m1,Nat.cast_one]; change L ≤ _; linarith)
    have rows : rowCount N * (b+1) ≤ M-1 := by
      have e : (rowCount N:ℝ) * (b+1) ≤ M-1 := by
        nlinarith [mul_le_mul_of_nonneg_right (rows_bound N hn hL)
          (show 0 ≤ (b:ℝ)+1 by positivity),show (rowCount N:ℝ) ≤ 6*L from rows_bound N hn hL]
      have a : rowCount N * (b+1) + 1 ≤ M := by exact_mod_cast (show (rowCount N:ℝ) * (b+1) + 1 ≤ M by linarith)
      omega
    refine le_trans (Nat.add_le_add w (Nat.pow_le_pow_right (by decide : 0 < 2) rows)) ?_
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel m1]
  · have hb : 0 < b := hk.trans_le kb
    have rat : (3*n/k:ℝ) ≤ (256*n*L/M:ℝ)*(b/k:ℝ) := by
      have e : 3*(M:ℝ) ≤ 256*L*b := by nlinarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos kb : (0:ℝ) < b.choose k)]
    refine (choose_upper n k hk kn).trans ((pow_le_pow_left₀ (by positivity) rat k).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (choose_ratio b k kb) (by positivity)

/-- Proposition 5 with absolute constant 256. -/
theorem cover_scale (hk : 0 < k) (kn : k ≤ n) (large : 4 ≤ bits (n.choose k))
    (lo : bits (n.choose k) ≤ M) (hi : (M:ℝ) ≤ n*bits (n.choose k)) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
    (optimum n k M each:ℝ) ≤ 256*bits (n.choose k)^2 *
      min (n.choose k:ℝ) ((256*n*bits (n.choose k)/M:ℝ)^k) := by
  let N := n.choose k
  let L := bits N
  have hn := Nat.choose_pos kn
  have pos : 0 < L := by change 0 < bits (n.choose k); linarith
  have pm : (0:ℝ) < M := by linarith
  obtain ⟨ok,serial⟩ := optimum_serial kn ((bits_width _ _ hn).mp lo) each
  have weak : (optimum n k M each:ℝ) ≤ 256*L^2*N := by
    have b := Nat.mul_le_mul_right (rowCount N) (Nat.sub_le N 1)
    refine le_trans (by exact_mod_cast serial.trans b :
      (optimum n k M each:ℝ) ≤ N*(rowCount N:ℝ)) ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rows_bound _ hn large).trans (by change 6*L ≤ _; nlinarith [show 4 ≤ L from large])
  refine ⟨ok,?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min weak ?_
  by_cases e : 32*k*bits (n.choose k) ≤ M
  · obtain ⟨b,kb,bn,width,ratio⟩ := block_choice hk kn large e hi
    have length := (optimum_cover b kb bn width each).2
    have bound := blocks_bound _ _ (Nat.choose_pos kb) (Nat.choose_le_choose k bn) large
    refine le_trans (Nat.cast_le.mpr length) ?_
    rw [Nat.cast_mul]
    exact bound.trans (mul_le_mul (by nlinarith [sq_nonneg (bits (n.choose k))]) ratio
      (by positivity) (by positivity))
  · refine weak.trans (mul_le_mul_of_nonneg_left ((choose_upper n k hk kn).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)) (by positivity))
    rw [div_le_div_iff₀ (by positivity) pm]
    have b : 3*(M:ℝ) ≤ 256*bits (n.choose k)*k := by nlinarith
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]

end SparseParity

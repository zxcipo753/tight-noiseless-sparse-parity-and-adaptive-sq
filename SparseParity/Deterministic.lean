module
public import SparseParity.Logarithmic
@[expose] public section
noncomputable section
open Finset Real Filter
namespace SparseParity
variable {n k M : ℕ}

/-- The covering bound with a single deterministic program for all supports. -/
theorem deterministic_cover (hk : 0 < k) (kn : k ≤ n) (large : ((4:ℕ):ℝ) ≤ bits (n.choose k))
    (lo : bits (n.choose k) ≤ M) (hi : (M:ℝ) ≤ n*bits (n.choose k)) :
    ∃ (a r : ℕ) (W : Type) (_ : Fintype W) (P : Program n k a r W),
      Fintype.card W ≤ 2^M ∧ (∀ s, ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ identify P s) ∧
      (a:ℝ)*r ≤ ((256:ℕ):ℝ)*bits (n.choose k)^2 *
        min (n.choose k:ℝ) ((((256:ℕ):ℝ)*n*bits (n.choose k)/M:ℝ)^k) := by
  simp only [Nat.cast_ofNat] at large ⊢
  let N := n.choose k
  let L := bits N
  have hn := Nat.choose_pos kn
  have pos : 0 < L := by change 0 < bits (n.choose k); linarith
  have pm : (0:ℝ) < M := by linarith
  by_cases z : (n.choose k:ℝ) ≤ (256*n*bits (n.choose k)/M:ℝ)^k
  · have b : 0 < blockCount N N := by
      have := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
      apply Nat.ceil_pos.mpr
      positivity
    have acc : 3*(N-1) ≤ 2^rowCount N := by
      refine le_trans ?_ (row_accuracy N N hn hn le_rfl)
      exact Nat.mul_le_mul (by omega) (Nat.sub_le N 1)
    have size : n.choose k = (N-1)+1 := by unfold N; omega
    obtain ⟨P,ok⟩ := smallest_width n k _ _ size acc
    refine ⟨_,_,_,inferInstance,P,by rw [Fintype.card_fin,← size]; exact (bits_width _ _ hn).mp lo,ok,?_⟩
    rw [min_eq_left z,mul_comm]
    exact mul_le_mul ((rows_bound _ hn large).trans
      (by nlinarith [show 4 ≤ L from large] : 6*L ≤ 256*L^2))
      (Nat.cast_le.mpr (Nat.sub_le N 1)) (by positivity) (by positivity)
  have e : 32*k*bits (n.choose k) ≤ M := by
    by_contra h
    apply z
    refine (choose_upper n k hk kn).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [div_le_div_iff₀ (by positivity) pm]
    have b : 3*(M:ℝ) ≤ 256*bits (n.choose k)*k := by nlinarith
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨b,kb,bn,width,ratio⟩ := block_choice hk kn large e hi
  obtain ⟨size,P,ok⟩ := fixed_blocks n k b kb bn
  refine ⟨_,_,_,inferInstance,P,size.trans_le width,fun s => le_trans (by norm_num) (ok s),?_⟩
  rw [min_eq_right (le_of_not_ge z)]
  have bound := blocks_bound _ _ (Nat.choose_pos kb) (Nat.choose_le_choose k bn) large
  exact bound.trans (mul_le_mul (by nlinarith [sq_nonneg (bits (n.choose k))]) ratio
    (by positivity) (by positivity))

theorem log_memory (a C A : ℝ) (ha : 0 < a) (hp : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k M T : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (k:ℝ) ≤ C*log n → (T:ℝ) ≤ (n:ℝ)^A → ∀ each, feasible n k M T each →
      c*n*(log n)^2 ≤ M := by
  obtain ⟨c,pc,ev⟩ := polynomial_memory a A ha hp
  refine ⟨c*a/2,by positivity,?_⟩
  filter_upwards [ev,eventual_logs (max 1024 C) (1/4) (by norm_num)] with n mem hn
  intro k M T hk kn low high time each ok
  have big : 1024 ≤ log n := (le_max_left _ _).trans hn.1
  have pp : 0 < log n := by linarith
  have poly : (k:ℝ) ≤ (log n)^2 := by nlinarith [show C ≤ log n from (le_max_right _ _).trans hn.1]
  have h := (entropy_range _ rfl big (by linarith [hn.2.2]) hk kn poly).1
  refine le_trans ?_ (mem k M T hk kn low time each ok)
  rw [show c*a/2*n*(log n)^2 = c*n*(a*log n*log n/2) by ring]
  exact mul_le_mul_of_nonneg_left (le_trans (by gcongr) h) (by positivity)

end SparseParity

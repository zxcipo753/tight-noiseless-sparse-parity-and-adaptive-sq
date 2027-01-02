module
public import SparseParity.Exposure
public import SparseParity.Complexity
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity

theorem parity_odd {n k : ℕ} (s : Support n k) (x : Cube n) :
    parity s x = true ↔ Odd #{i ∈ s.val | x i = true} := by
  unfold parity walsh
  rw [decide_eq_true_eq,prod_ite (fun _ => (-1:ℝ)) (fun _ => 1),prod_const,prod_const,
    one_pow,mul_one,neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℝ) ≠ 1)]

theorem sparse_queries (n k : ℕ) (hn : 2 ≤ n.choose k) (τ : ℝ) (ht : 0 < τ) (hh : τ < 1/2) :
    let A := 1/τ^2
    let N : ℝ := n.choose k
    let f := fun s : Support n k => walsh s.val
    (∀ (C : Type) [Fintype C] (q : ℕ) (p : C → ℝ) (t : C → Tree (Cube n) (Support n k) q),
      (∀ c, 0 ≤ p c) → ∑ c, p c = 1 → succeeds cubeLaw f τ q p t → sqScale A N ≤ 8*q) ∧
    solves cubeLaw f τ univ (queryBudget A N) ∧ (queryBudget A N : ℝ) ≤ 2^43 * sqScale A N := by
  have sign (i : Support n k) (x : Cube n) : |walsh i.val x| = 1 := by
    rw [parity_sign]; split <;> norm_num
  have h := adaptive_queries cubeLaw (fun _ => by unfold cubeLaw; positivity)
    (cube_total n) (fun i : Support n k => walsh i.val) sign cube_orth
    (by rwa [support_card]) τ ht hh
  simpa only [support_card, Nat.cast_ofNat] using h

def blockCount (N q : ℕ) := ⌈(1+log N)*N/q⌉₊
def rowCount (N : ℕ) := ⌈log ((N:ℝ)*(log N+2))/log 2⌉₊ + 3

theorem probabilistic_cover (N q X H : ℕ) (hn : 0 < N) (hq : 0 < q) (hx : 0 < X)
    (hit : X*q = N*H) :
    N*(X-H)^blockCount N q < X^blockCount N q := by
  let a := blockCount N q
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have p : (0:ℝ) < q := by exact_mod_cast hq
  have x : (0:ℝ) < X := by exact_mod_cast hx
  have count : (1+log N)*N/q ≤ a := Nat.le_ceil _
  have bound : log N + (a:ℝ)*(-(q:ℝ)/N) < 0 := by
    rw [div_le_iff₀ p] at count
    rw [← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ n]
    linarith
  have e : (N:ℝ)*exp (-(q:ℝ)/N)^a < 1 := by
    rw [← exp_nat_mul,← exp_log n,← exp_add]
    simpa only [exp_log n,exp_zero] using exp_lt_exp.mpr bound
  have l : ((X-H:ℕ):ℝ) ≤ X*exp (-(q:ℝ)/N) := by
    by_cases le : H ≤ X
    · rw [Nat.cast_sub le]
      have eq : (X:ℝ)*(-(q:ℝ)/N + 1) = X-H := by
        field_simp
        linarith [show (X:ℝ)*q = N*H by exact_mod_cast hit]
      exact eq.ge.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) x.le)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le)]; simp; positivity
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l a) n.le
  rw [mul_pow] at h
  have endBound : (N:ℝ)*((X-H:ℕ):ℝ)^a < (X:ℝ)^a :=
    h.trans_lt (by linarith [mul_lt_mul_of_pos_left e (pow_pos x a)])
  exact_mod_cast endBound

theorem row_accuracy (N q : ℕ) (hn : 0 < N) (hq : 0 < q) (le : q ≤ N) :
    8*blockCount N q*q ≤ 2^rowCount N := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have p : (0:ℝ) < q := by exact_mod_cast hq
  have l := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  have a : (blockCount N q : ℝ) < (1+log N)*N/q + 1 := Nat.ceil_lt_add_one (by positivity)
  have k : (blockCount N q : ℝ)*q ≤ N*(log N+2) := by
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ p] at a
    linarith [show (q:ℝ) ≤ N by exact_mod_cast le]
  let r := ⌈log ((N:ℝ)*(log N+2))/log 2⌉₊
  have b : (N:ℝ)*(log N+2) ≤ 2^r := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)
  have c : (8:ℝ)*blockCount N q*q ≤ 2^(r+3) := by rw [pow_add]; linarith
  exact_mod_cast c

theorem fixed_blocks (n k b : ℕ) (hk : k ≤ b) (hn : b ≤ n) :
    let N := n.choose k
    let A := blockCount N (b.choose k)
    let r := rowCount N
    Fintype.card (Store n k b r) = N + 2^(r*(b+1)) ∧
    ∃ P : Program n k A r (Store n k b r), ∀ s, 7/8 ≤ identify P s := by
  intro N A r
  have hN := Nat.choose_pos (hk.trans hn)
  have hq := Nat.choose_pos hk
  have budget := probabilistic_cover _ _ _ _ hN hq (Nat.choose_pos hn) (Nat.choose_mul hk)
  obtain ⟨B,hit⟩ := finite_cover n k b A hk budget
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Support n k) by
    rw [support_card]; exact hN)
  refine ⟨store_size _ _ _ _,learner B s r,fun t =>
    le_trans ?_ (buffered_success B s t r (hit t))⟩
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  push_cast
  have e : (8:ℝ)*A*b.choose k ≤ 2^r := by exact_mod_cast row_accuracy _ _ hN hq (Nat.choose_le_choose k hn)
  linarith

end SparseParity

module
public import SparseParity.Likelihood
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {W : Type} [Fintype W] {n k : ℕ}

theorem tv_event (q f g : W → ℝ) (hq : ∀ w, 0 ≤ q w)
    (mq : ∑ w, q w = 1) (mf : ∑ w, q w * f w = 1) (hg : ∀ w, g w = 0 ∨ g w = 1) :
    ∑ w, q w * f w * g w ≤ (∑ w, q w * g w) + (∑ w, q w * |f w-1|)/2 := by
  have h (w) : 2 * (q w * f w * g w) ≤ 2 * (q w * g w) +
      q w * |f w-1| + q w * f w - q w := by
    rcases hg w with e|e <;> rw [e]
    · linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f w-1)) (hq w)]
    · linarith [mul_le_mul_of_nonneg_left (le_abs_self (f w-1)) (hq w)]
  have e := sum_le_sum (s := univ) (fun w _ => h w)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,mf,mq] at e
  linarith

def streamSuccess (d : StreamEdge W (Row n)) (root : W) (T : ℕ) (out : W → Support n k) :=
  (∑ s, massOf d (trueWeight s) 0 T (seed _ root) (fun l => out (l T).1 = s)) / n.choose k

theorem one_row (d : StreamEdge W (Row n)) (root : W) (T : ℕ) (out : W → Support n k)
    (kn : k ≤ n) (r : ℕ) (hr : 0 < r) :
    streamSuccess d root T out ≤ 1/(n.choose k:ℝ) +
      √(2*T*((2*r-1)^k * (Fintype.card W:ℝ)^(1/(r:ℝ))) / n.choose k) := by
  let N : ℝ := n.choose k
  have hn : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos kn
  let C := (2*(r:ℝ)-1)^k * (Fintype.card W:ℝ)^(1/(r:ℝ))
  obtain ⟨q,f,hq,hf,mq,_,law,cost⟩ := likelihood_budget (k := k) d (seed _ root) r hr T
  let tv := fun s => (∑ w, q w * |f s w-1|)/2
  let g := fun s w => if out w = s then (1:ℝ) else 0
  have mf (s) : ∑ w, q w * f s w = 1 := by
    simpa [path_const d (trueWeight s) 0 T (seed _ root) 1 (true_total s)] using law s (fun _ => 1)
  have event (s) : massOf d (trueWeight s) 0 T (seed _ root) (fun l => out (l T).1 = s)
      ≤ (∑ w, q w * g s w) + tv s := by
    refine le_trans (le_of_eq ?_) (tv_event q (f s) (g s) hq mq (mf s)
      (fun _ => by unfold g; split <;> simp))
    rw [law]
    unfold massOf
    apply congrArg (pathEval _ _ _ _ _)
    funext l
    by_cases e : out (l T).1 = s <;> simp [e,g]
  have bound : ∑ s, tv s ^ 2 ≤ 2*T*C := by
    refine le_trans (sum_le_sum fun s _ => tv_bound univ q (f s)
      (fun w _ => hq w) (fun w _ => hf s w) mq (mf s)) ?_
    simp_rw [div_eq_mul_inv,← sum_mul]
    unfold C
    linarith
  have small : (∑ s, tv s) / N ≤ √(2*T*C/N) := by
    have b := weighted_power (fun _ : Support n k => 1) tv (fun _ => zero_le_one)
      (fun _ => div_nonneg (sum_nonneg fun w _ => mul_nonneg (hq w) (abs_nonneg _)) (by norm_num)) 1
    simp only [one_mul,sum_const,card_univ,support_card,nsmul_eq_mul,mul_one,pow_one] at b
    apply le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (by positivity) hn]
    have e : (∑ s, tv s)^2 ≤ N*(2*T*C) := b.trans (mul_le_mul_of_nonneg_left bound hn.le)
    linarith [mul_le_mul_of_nonneg_right e hn.le]
  have base : ∑ s, ∑ w, q w * g s w = 1 := by
    rw [sum_comm]; simpa [g] using mq
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun s _ => event s) hn.le) ?_
  rw [sum_add_distrib,base,add_div]
  exact add_le_add_right small _

theorem choose_ratio (n k : ℕ) (hk : k ≤ n) :
    ((n:ℝ)/k)^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have kn : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hk
      have e : (((n:ℝ)+1)/((k:ℝ)+1))^k ≤ n.choose k := by
        by_cases z : k = 0
        · simp [z]
        refine le_trans (pow_le_pow_left₀ (by positivity) ?_ k) (ih n (by omega))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      rw [Nat.cast_succ,Nat.cast_succ,pow_succ]
      refine le_trans (mul_le_mul_of_nonneg_right e (by positivity)) (le_of_eq ?_)
      rw [← mul_div_assoc,div_eq_iff (by positivity),mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq n k

end SparseParity

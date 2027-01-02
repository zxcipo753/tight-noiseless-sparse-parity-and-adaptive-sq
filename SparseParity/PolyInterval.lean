module
public import SparseParity.PolyTuple
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {n d : ℕ} {S W R : Type}

abbrev ShortList (S : Type) (B : ℕ) := {U : Finset S // U.card ≤ B}
def containsTarget {B : ℕ} (U : ShortList S B) (s : S) := s ∈ U.val

theorem small_deletions [Fintype W] [Fintype R] [Fintype S] [Inhabited R]
    (d : StreamEdge W R) (q : R → ℝ) (P : S → R → ℝ) (l : History W R)
    (hq : ∀ x, 0 ≤ q x) (mq : ∑ x, q x = 1) (hp : ∀ s x, 0 ≤ P s x)
    (ratio : ∀ s x, P s x ≤ 2*q x) (H : ℝ) (hh : 1 ≤ H) (t B : ℕ) :
    eraseBudget d q l P H (@containsTarget S B) (t+1) (4*H^3*B) := by
  intro i _ j _ a
  let g := fun s z w => if containsTarget (a z w) s then (1:ℝ) else 0
  have bound (s) := final_view d q (P s) H l hq (hp s) hh (ratio s) i j t (g s)
    (fun _ _ => by unfold g; split <;> norm_num)
  refine le_trans ?_ ((sum_le_sum (s := univ) fun s _ => bound s).trans ?_)
  · apply sum_le_sum
    intro s _
    unfold massOf clipped
    apply path_mono d _ _ _ l (hp s)
    intro m _
    by_cases e : passed d q (P s) H 0 (t+1) m <;>
      by_cases b : containsTarget (a (snapshot i j (t+1) m) (m (t+1)).1) s <;> simp [g,e,b]
  · rw [← mul_sum,← path_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (path_const d q 0 (t+1) l (B:ℝ) mq).le
    apply path_mono d _ _ _ l hq
    intro m _
    let U := a (snapshot i j (t+1) m) (m (t+1)).1
    have e : (univ.filter fun s => containsTarget U s) = U.val := by
      apply Finset.ext
      intro s
      exact ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr ⟨mem_univ _,b⟩⟩
    unfold g
    rw [sum_boole]
    exact_mod_cast ((congrArg Finset.card e).le.trans U.property)

theorem poly_leaf (l : List (Coeff n d)) (h : ℕ) (ok : admissible h l) :
    ∑ a, polyFair a * density polyRatio l a ≤ 1 + 2^l.length/(2:ℝ)^h := by
  have eq : ∑ a, polyFair a * density polyRatio l a = (twist true l ∅ + twist false l ∅)/2 := by
    rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool]
    unfold twist polyFair
    simp only [signEval,prod_empty,one_mul,← mul_sum,Nat.cast_ofNat]
    ring
  rw [eq]
  linarith [tuple_poly l h ok true,tuple_poly l h ok false]

theorem poly_moment (n d h m : ℕ) :
    rowMoment polyFair polyRatio (@containsTarget (Coeff n d) (2^m*(exceptional n d h).card))
      (m+1) (1 + 2^(m+1)/(2:ℝ)^h) := by
  intro f hf
  let B := 2^m*(exceptional n d h).card
  let U : ShortList (Coeff n d) B := ⟨∅,Nat.zero_le _⟩
  let cost := fun (a : PolyRow n) (u : ShortList (Coeff n d) B) =>
    ∑ s, if containsTarget u s then 0 else f s * polyRatio s a
  choose chooseSet _ best using fun a => (univ : Finset (ShortList (Coeff n d) B)).exists_min_image
    (cost a) ⟨U,mem_univ _⟩
  have hp (a u) : 0 ≤ cost a u := sum_nonneg fun s _ => by
    split; exact le_rfl; exact mul_nonneg (hf _) (poly_range _ _).1
  refine ⟨chooseSet,?_⟩
  refine deletion_moment univ polyFair (fun _ => by unfold polyFair; positivity)
    f polyRatio (fun _ _ => (poly_range _ _).1) (polyNext h) _ _
    (sum_nonneg fun _ _ => hf _) (by positivity) hf
    (fun l => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i))
    (admissible h) rfl (fun l hl i hi => by rw [admissible]; exact ⟨hi,hl⟩) (m+1)
    (fun l hl len => by simpa only [len] using poly_leaf l h hl)
    (fun a => cost a (chooseSet a)) (fun a => hp _ _) ?_
  intro a l len
  let u : ShortList (Coeff n d) B := ⟨forbidden h l,(forbidden_size h l).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ len)))⟩
  refine (best a u (mem_univ _)).trans (le_of_eq ?_)
  unfold cost
  have eq : polyNext h l = univ.filter (fun s => ¬ containsTarget u s) := by
    apply Finset.ext
    intro s
    exact ⟨fun a => mem_filter.mpr ⟨mem_univ _,mem_compl.mp a⟩,
      fun a => mem_compl.mpr (mem_filter.mp a).2⟩
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases e : containsTarget u s <;> simp [e]

def polySuccess (edge : StreamEdge W (PolyRow n)) (root : W) (T : ℕ) (out : W → Coeff n d) :=
  (∑ f, massOf edge (polyWeight f) 0 T (seed _ root) (fun l => out (l T).1 = f)) /
    ((2:ℕ):ℝ)^dimPoly n d

theorem polynomial_interval [Fintype W] (edge : StreamEdge W (PolyRow n)) (root : W)
    (T : ℕ) (out : W → Coeff n d) (H : ℝ) (hh : 1 ≤ H) (m h : ℕ) :
    polySuccess edge root T out * 2^dimPoly n d ≤
      H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        ((2:ℝ)^dimPoly n d * intervalFactor (1+2^(m+1)/(2:ℝ)^h) H (Fintype.card W) (j+1) m +
          ((j+1:ℕ):ℝ)*(4*H^3*((2^m*(exceptional n d h).card:ℕ):ℝ))) := by
  let B := 2^m*(exceptional n d h).card
  let : Nonempty (ShortList (Coeff n d) B) := ⟨⟨∅,Nat.zero_le _⟩⟩
  have pos (a : PolyRow n) : 0 ≤ polyFair a := by unfold polyFair; positivity
  have hp (f : Coeff n d) (a) : 0 ≤ polyWeight f a :=
    mul_nonneg (pos a) (poly_range f a).1
  have le (f : Coeff n d) (a) : polyWeight f a ≤ 2 * polyFair a := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (poly_range _ _).2 (pos _)
  unfold polySuccess
  simp only [Nat.cast_ofNat]
  rw [div_mul_cancel₀ _ (by positivity)]
  have e := interval_bound edge polyFair (seed _ root) polyRatio (@containsTarget (Coeff n d) B)
    m (1 + 2^(m+1)/(2:ℝ)^h) H pos (poly_total n) (fun _ _ => (poly_range _ _).1)
    planted_total (by positivity) hh (poly_moment n d h m) T out (fun _ => 4*H^3*B)
    (fun j _ => small_deletions edge polyFair polyWeight _ pos (poly_total n) hp le H hh j B)
  rw [polynomial_count,Nat.cast_pow,Nat.cast_ofNat] at e
  exact e

end SparseParity

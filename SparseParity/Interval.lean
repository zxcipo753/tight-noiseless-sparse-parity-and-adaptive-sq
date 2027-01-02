module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace SparseParity

variable {S X W : Type}

theorem list_charge (s : Finset S) (w : Finset W) (H : ℝ) (q : W → ℝ)
    (K : S → W → ℝ) (pos : ∀ i j, 0 ≤ K i j) (sub : ∀ i ∈ s, ∑ j ∈ w, K i j ≤ 1) :
    H * ∑ j ∈ w, q j * (#{i ∈ s | H*q j < K i j} : ℝ) ≤ s.card := by
  calc
    _ = ∑ j ∈ w, ∑ _i ∈ s.filter (fun i => H*q j < K i j), H*q j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp; ring
    _ ≤ ∑ j ∈ w, ∑ i ∈ s, K i j := by
      refine sum_le_sum fun j _ => le_trans ?_
        (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => H*q j < K i j) s) (fun i _ _ => pos i j))
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum sub

/-- Recursive form of (7). At each admissible prefix the available
mass dominates the chosen tail, pointwise in the fresh row. -/
def extensions (next : List S → Finset S) (b : S → ℝ) : ℕ → List S → ℝ
  | 0, _ => 1
  | n+1, l => ∑ i ∈ next l, b i * extensions next b n (i::l)

theorem prefix_bound (next : List S → Finset S) (b : S → ℝ)
    (pos : ∀ i, 0 ≤ b i) (m : ℝ) (hm : 0 ≤ m) (n : ℕ) (l : List S)
    (tail : ∀ r : List S, r.length < n + l.length → m ≤ ∑ i ∈ next r, b i) :
    m^n ≤ extensions next b n l := by
  induction n generalizing l with
  | zero => simp [extensions]
  | succ n ih =>
    rw [extensions, pow_succ']
    refine (mul_le_mul_of_nonneg_right (tail l (by omega)) (pow_nonneg hm n)).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (pos i)
    exact ih _ (fun r hr => tail r (by simp only [List.length_cons] at hr; omega))

/-- Product of row likelihoods along a reversed prefix. -/
def density (D : S → X → ℝ) (l : List S) (x : X) :=
  (l.map (fun i => D i x)).prod

theorem tuple_average (rows : Finset X) (q : X → ℝ) (f : S → ℝ) (D : S → X → ℝ)
    (next : List S → Finset S) (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, 0 ≤ f i) (mass : ∀ l, ∑ i ∈ next l, f i ≤ F)
    (valid : List S → Prop) (step : ∀ l, valid l → ∀ i ∈ next l, valid (i::l))
    (n : ℕ) (l : List S) (hl : valid l)
    (leaf : ∀ r, valid r → r.length = n + l.length →
      ∑ x ∈ rows, q x * density D r x ≤ G) :
    ∑ x ∈ rows, q x * density D l x * extensions next (fun i => f i * D i x) n l ≤ G*F^n := by
  induction n generalizing l with
  | zero => simpa [extensions] using leaf l hl (by simp)
  | succ n ih =>
    simp_rw [extensions, mul_sum]
    rw [sum_comm, pow_succ', ← mul_assoc, mul_comm G, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass l) (by positivity : 0 ≤ G*F^n))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have bound := ih (i::l) (step l hl i hi) (fun r hr h => leaf r hr
      (by simp only [List.length_cons] at h; omega))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound (hf i))
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [density, List.map_cons, List.prod_cons]
    ring

theorem deletion_moment (rows : Finset X) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (f : S → ℝ) (D : S → X → ℝ) (hd : ∀ i x, 0 ≤ D i x)
    (next : List S → Finset S) (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, 0 ≤ f i) (mass : ∀ l, ∑ i ∈ next l, f i ≤ F)
    (valid : List S → Prop) (start : valid []) (step : ∀ l, valid l → ∀ i ∈ next l, valid (i::l))
    (p : ℕ) (leaf : ∀ r, valid r → r.length = p → ∑ x ∈ rows, q x * density D r x ≤ G)
    (m : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (tail : ∀ x r, r.length < p → m x ≤ ∑ i ∈ next r, f i * D i x) :
    ∑ x ∈ rows, q x * (m x)^p ≤ G*F^p := by
  refine le_trans ?_ (tuple_average rows q f D next F G hF hG hf mass valid step p [] start leaf)
  apply sum_le_sum
  intro x _
  simp only [density, List.map_nil, List.prod_nil, mul_one]
  exact mul_le_mul_of_nonneg_left
    (prefix_bound _ _ (fun i => mul_nonneg (hf i) (hd i x)) _ (hm x) p [] (tail x)) (hq x)

theorem positive_excess (s : Finset S) (d q : S → ℝ) (a : Finset S) (ha : a ⊆ s) :
    ∑ i ∈ a, d i ≤ ∑ i ∈ a, q i + ∑ i ∈ s, max (d i - q i) 0 := by
  refine le_trans ?_ (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => le_max_right (d i - q i) 0)) _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [le_max_left (d i - q i) 0]

end SparseParity

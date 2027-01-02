module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory
namespace SparseParity
section Streaming
variable {n k a r M : ℕ} {W : Type}
/-- Binary logarithm. -/ def bits (N : ℕ) := log N / log ((2:ℕ):ℝ)
/-- Binary input vector. -/ abbrev Cube (n : ℕ) := Fin n → Bool
/-- Input matrix in blocks. -/ abbrev Sample (n a r : ℕ) := Fin a → Fin r → Cube n
/-- One bit per row. -/ abbrev Layer (a r : ℕ) := Fin a → Fin r → Bool
/-- A k-subset of n positions. -/ abbrev Support (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)
/-- Product of the signs on s. -/ def walsh (s : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ s, if x i then (-1 : ℝ) else 1
/-- True for odd parity. -/ def parity (s : Support n k) (x : Cube n) := decide (walsh s.val x = -1)
/-- All noiseless labels. -/ def labels (s : Support n k) (x : Sample n a r) : Layer a r := fun i j => parity s (x i j)
/-- Start, row moves, block maps and decoder. -/ abbrev Program (n k a r : ℕ) (W : Type) :=
  W × (Fin a → Fin r → W → Cube n → Bool → W) × (Fin a → W → W) × (W → Support n k)
/-- Process one block in order, then relabel the state. -/
def runBlock (P : Program n k a r W) (x : Sample n a r) (y : Layer a r)
    (w : W) (i : Fin a) : W :=
  P.2.2.1 i ((List.finRange r).foldl (fun v j => P.2.1 i j v (x i j) (y i j)) w)
/-- Final state. -/ def leaf (P : Program n k a r W) (x : Sample n a r) (y : Layer a r) : W :=
  (List.finRange a).foldl (runBlock P x y) P.1
/-- Decoded support. -/ def predict (P : Program n k a r W) (x : Sample n a r) (s : Support n k) :=
  P.2.2.2 (leaf P x (labels s x))
/-- Fraction correct over uniform inputs for s. -/ def identify (P : Program n k a r W) (s : Support n k) : ℝ :=
  (#{x | predict P x s = s} : ℝ) / Fintype.card (Sample n a r)
/-- Success for a uniform support. -/ def average (P : Program n k a r W) : ℝ :=
  (∑ s, identify P s) / n.choose k
open scoped Classical
/-- A distribution on programs achieves success ≥ 2/3 per support or on average. -/
def feasible (n k M T : ℕ) (each : Bool) :=
  ∃ (a r : ℕ) (W C : Type) (_ : Fintype W) (_ : Fintype C)
    (p : C → ℝ) (P : C → Program n k a r W),
    a*r = T ∧ Fintype.card W ≤ 2^M ∧ (∀ c, 0 ≤ p c) ∧ (∑ c, p c = 1) ∧
      (if each then ∀ s, ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ∑ c, p c * identify (P c) s
       else ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ∑ c, p c * average (P c))
/-- Least feasible sample count, else zero. -/ def optimum (n k M : ℕ) (each : Bool) :=
  if h : ∃ t, feasible n k M t each then Nat.find h else 0
/-- Ratio of nℓ to memory M. -/ def scaleRatio (n k M : ℕ) := n * bits (n.choose k) / M
/-- Natural-log sample scale. -/ def tradeScale (n k M : ℕ) :=
  log (bits (n.choose k)) + min (log (n.choose k)) (k * log (scaleRatio n k M))

/-- Theorem 1. Attainment, minimality and both bounds, uniformly in k and M. -/
theorem one_pass_tradeoff (sufficient : 2^2048 ≤ n) (hk : 1 ≤ k) (kn : k ≤ n/2)
    (lo : ⌈bits (n.choose k)⌉₊ ≤ M)
    (hi : (M:ℝ) ≤ (n:ℝ)*bits (n.choose k)/2^28) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
    (∀ T, feasible n k M T each → optimum n k M each ≤ T) ∧
    8 ≤ optimum n k M each ∧
    tradeScale n k M / ((2050:ℕ):ℝ) ≤ log (optimum n k M each) ∧
    log (optimum n k M each) ≤ ((10:ℕ):ℝ) * tradeScale n k M := by sorry
/-- Corollary 2. Logarithmic sparsity at proportional memory, with a separate buffer. -/
theorem log_sparsity (a C c D : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ k M : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (k:ℝ) ≤ C*log n → c*n*k ≤ M → (M:ℝ) ≤ D*n*k → ∀ each : Bool,
        let y := log (optimum n k M each)
        let x := log n
        (k:ℝ)*log x/((4096:ℕ):ℝ) ≤ y ∧ y ≤ ((60:ℕ):ℝ)*k*log x ∧
        a*x*log x/((4096:ℕ):ℝ) ≤ y ∧ y ≤ ((60:ℕ):ℝ)*C*x*log x ∧
        ∃ b t : ℕ, feasible n k b t each ∧ (b:ℝ) ≤ ((64:ℕ):ℝ)*C*n*x^2 ∧ (t:ℝ) ≤ ((24:ℕ):ℝ)*C*x^2 := by sorry
/-- Corollary 2. Necessary memory at logarithmic sparsity for a fixed polynomial budget. -/
theorem log_memory (a C A : ℝ) (ha : 0 < a) (hp : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k M T : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (k:ℝ) ≤ C*log n → (T:ℝ) ≤ (n:ℝ)^A → ∀ each, feasible n k M T each →
      c*n*(log n)^2 ≤ M := by sorry
/-- Corollary 2. Necessary memory for weights from a ln n through n/2. -/
theorem polynomial_memory (a A : ℝ) (ha : 0 < a) (hp : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k M T : ℕ, 0 < k → k ≤ n/2 →
      a*log n ≤ k → (T:ℝ) ≤ (n:ℝ)^A → ∀ each, feasible n k M T each →
      c*n*bits (n.choose k) ≤ M := by sorry
/-- Corollary 2. Sufficient memory and sample count for full buffering. -/
theorem full_buffer (hk : 0 < k) (kn : k ≤ n/2) (big : ((1024:ℕ):ℝ) ≤ log n) (each : Bool) :
    ∃ M T : ℕ, feasible n k M T each ∧ (M:ℝ) ≤ ((16:ℕ):ℝ)*n*bits (n.choose k) ∧
      (T:ℝ) ≤ ((6:ℕ):ℝ)*bits (n.choose k) := by sorry
/-- Corollary 3. Both exponents with a uniform error for the two integer budgets. -/
theorem small_sparsities (C δ ε : ℝ) (hc : 0 < C) (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ C * bits n → ∀ each : Bool,
      let a := ⌊(n:ℝ)*k/bits n⌋₊
      let b := ⌊(n:ℝ)^(1-δ)⌋₊
      |log (optimum n k a each)| ≤ ε*k*log n ∧
      |log (optimum n k b each) - δ*k*log n| ≤ ε*k*log n := by sorry
end Streaming
section Queries
variable {X I : Type} [Fintype X]
/-- Weighted inner product. -/ def corr (μ g f : X → ℝ) : ℝ := ∑ x, μ x * g x * f x
/-- Bounded on both labels. -/ def Query (X : Type) := {ψ : X → ℝ → ℝ // ∀ x y, |y| = 1 → |ψ x y| ≤ 1}
/-- Expected query value. -/ def exactAnswer (μ : X → ℝ) (f : X → ℝ) (ψ : Query X) :=
  ∑ x, μ x * ψ.val x (f x)
/-- Reply error at most τ. -/ def legal (μ : X → ℝ) (f : X → ℝ) (τ : ℝ) (o : Query X → ℝ) :=
  ∀ ψ, |exactAnswer μ f ψ - o ψ| ≤ τ
/-- Adaptive strategy of fixed depth with a branch for each real reply. -/
def Tree (X I : Type) : ℕ → Type
  | 0 => I
  | q+1 => Query X × (ℝ → Tree X I q)
/-- Every legal reply sequence leads to the target index. -/
def wins (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) : (q : ℕ) → Tree X I q → I → Prop
  | 0, t, i => t = i
  | q+1, t, i => ∀ r, |exactAnswer μ (f i) t.1 - r| ≤ τ → wins μ f τ q (t.2 r) i
variable (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ)
/-- One tree wins on the whole list. -/ def solves (s : Finset I) (q : ℕ) :=
  ∃ t : Tree X I q, ∀ i ∈ s, wins μ f τ q t i
end Queries
open scoped Classical
section QueriesAndCovers
variable {I X : Type} [Fintype I] {n k M : ℕ}
/-- Oracle with history. -/ abbrev Reply (X : Type) := List (Query X × ℝ) → Query X → ℝ
/-- Follow a tree with the newest exchange first in the transcript. -/
def interact (o : Reply X) : (q : ℕ) → Tree X I q → List (Query X × ℝ) → I
  | 0,t,_ => t
  | q+1,t,h => interact o q (t.2 (o h t.1)) ((t.1,o h t.1)::h)
variable [Fintype X]
/-- Measurable success with probability at least two thirds per target and legal oracle. -/
def possibleQueries (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) (q : ℕ) :=
  ∃ (C : Type) (_ : MeasurableSpace C) (ν : Measure C) (_ : IsProbabilityMeasure ν)
    (t : C → Tree X I q), ∀ i (o : Reply X), (∀ h, legal μ (f i) τ (o h)) →
    MeasurableSet {c | interact o q (t c) [] = i} ∧ ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ν.real {c | interact o q (t c) [] = i}
/-- Least feasible depth, else zero. -/ def queryMinimum (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) :=
  if h : ∃ q, possibleQueries μ f τ q then Nat.find h else 0
/-- Query scale with base conversion. -/ def sqScale (A N : ℝ) :=
  1 + N/A + log (1 + log (min A N) / (log ((2:ℕ):ℝ) + max 0 (log A - log N))) / log ((2:ℕ):ℝ)
/-- Depth allowed for the two phases of the deterministic search. -/
def queryBudget (A N : ℝ) : ℕ :=
  ⌊log (log A / max (((40:ℕ):ℝ)*log ((2:ℕ):ℝ)) (log A - log N)) / log (((11:ℕ):ℝ)/((10:ℕ):ℝ))⌋₊ + 1 +
    ⌈N / (A / ((2:ℕ):ℝ)^43)⌉₊
/-- Theorem 4 and §7. Minimum depth and a deterministic strategy with certain success. -/
theorem minimum_queries (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I)
    (τ : ℝ) (ht : 0 < τ) (hh : τ < 1/((2:ℕ):ℝ)) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    let Q := queryMinimum μ f τ
    possibleQueries μ f τ Q ∧ (∀ q, possibleQueries μ f τ q → Q ≤ q) ∧
      sqScale A N ≤ ((8:ℕ):ℝ)*Q ∧ Q ≤ queryBudget A N ∧
      solves μ f τ univ (queryBudget A N) ∧ (queryBudget A N : ℝ) ≤ ((2:ℕ):ℝ)^43 * sqScale A N := by sorry
/-- Section 7. Exact identification in one query and impossibility at tolerance ≥ 1/2. -/
theorem query_endpoints (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I) :
    queryMinimum μ f 0 = 1 ∧ solves μ f 0 univ 1 ∧
    (∀ τ : ℝ, 1/((2:ℕ):ℝ) ≤ τ → ∀ q, ¬ possibleQueries μ f τ q) := by sorry
/-- Proposition 5. One deterministic program meets the success threshold for every support. -/
theorem deterministic_cover (hk : 0 < k) (kn : k ≤ n) (large : ((4:ℕ):ℝ) ≤ bits (n.choose k))
    (lo : bits (n.choose k) ≤ M) (hi : (M:ℝ) ≤ n*bits (n.choose k)) :
    ∃ (a r : ℕ) (W : Type) (_ : Fintype W) (P : Program n k a r W),
      Fintype.card W ≤ 2^M ∧ (∀ s, ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ identify P s) ∧
      (a:ℝ)*r ≤ ((256:ℕ):ℝ)*bits (n.choose k)^2 *
        min (n.choose k:ℝ) ((((256:ℕ):ℝ)*n*bits (n.choose k)/M:ℝ)^k) := by sorry
end QueriesAndCovers
section Paths
variable {W R S A : Type} [Fintype R]
/-- Time-indexed state transition. -/ abbrev StreamEdge (W R : Type) := ℕ → W → R → W
/-- State and incoming row by time. -/ abbrev History (W R : Type) := ℕ → W × R
/-- Store next state and row. -/ def advance (d : StreamEdge W R) (j : ℕ) (h : History W R) (x : R) : History W R :=
  Function.update h (j+1) (d j (h j).1 x,x)
/-- Average a test over fresh rows at steps a through t minus one. -/
def pathEval (d : StreamEdge W R) (q : R → ℝ) (a : ℕ) :
    ℕ → History W R → (History W R → ℝ) → ℝ
  | 0, h, g => g h
  | t+1, h, g => if a ≤ t then
      pathEval d q a t h (fun l => ∑ x, q x * g (advance d t l x))
    else g h
/-- Probability of an event under the path law. -/
def massOf (d : StreamEdge W R) (q : R → ℝ) (a t : ℕ) (h : History W R)
    (E : History W R → Prop) :=
  pathEval d q a t h (fun l => if E l then 1 else 0)
section Restarts
variable [Inhabited R] (d : StreamEdge W R) (q p : R → ℝ) (H : ℝ)
/-- Start at u with dummy rows. -/ def seed (R : Type) [Inhabited R] (u : W) : History W R := fun _ => (u,default)
/-- Fresh reference transition probability. -/ def transitionMass (a t : ℕ) (u w : W) :=
  massOf d q a t (seed R u) (fun h => (h t).1 = w)
/-- The pre-test mass exceeds H times the reference mass. Only earlier end times enter. -/
def listed (t a : ℕ) (u w : W) : Prop :=
  H * transitionMass d q a t u w <
    massOf d p a t (seed R u) (fun h => (h t).1 = w ∧
      ∀ i j, a ≤ i → i < j → j < t → ¬ listed j i (h i).1 (h j).1)
termination_by t
/-- All tests from a through b minus one pass. -/ def passed (a b : ℕ) (h : History W R) : Prop :=
  ∀ i j, a ≤ i → i < j → j < b → ¬ listed d q p H j i (h i).1 (h j).1
/-- Two saved states and row j+1. -/ def snapshot (i j t : ℕ) (l : History W R) : W × W × R :=
  ((l (min i t)).1,(l (min j t)).1,if j < t then (l (j+1)).2 else default)
end Restarts
variable (d : StreamEdge W R) (q : R → ℝ) (h : History W R) [Inhabited R] [Fintype W] [Fintype S]
/-- Every selector on the saved record and current state costs at most B in summed mass. -/
def eraseBudget (P : S → R → ℝ) (H : ℝ) (erase : A → S → Prop) (t : ℕ) (B : ℝ) :=
  ∀ i < t, ∀ j < t, ∀ a : W × W × R → W → A,
    ∑ s, massOf d (P s) 0 t h (fun l => passed d q (P s) H 0 t l ∧
      erase (a (snapshot i j t l) (l t).1) s) ≤ B
/-- Moment term for order n+1. -/ def intervalFactor (G H : ℝ) (w t n : ℕ) :=
  (G^t * (w:ℝ)^2 / H^n) ^ (1 / ((n+1:ℕ):ℝ))
end Paths
section Interval
variable {W R S A : Type} [Fintype S] [Fintype R] [Fintype A] [Nonempty A] [Inhabited R] [Fintype W]
/-- Lemma 6. Tuple hypotheses and record budgets bound the sum of success probabilities. -/
theorem interval_lemma (d : StreamEdge W R) (q : R → ℝ) (h : History W R)
    (D : S → R → ℝ) (erase : A → S → Prop) (m : ℕ) (G H : ℝ)
    (hq : ∀ x, 0 ≤ q x) (mq : ∑ x, q x = 1)
    (hd : ∀ s x, 0 ≤ D s x) (mp : ∀ s, ∑ x, q x * D s x = 1)
    (hg : 0 ≤ G) (hh : 1 ≤ H) (I : Finset (Fin (m+1) → S))
    (tail : ∀ b : S → ℝ, (∀ s, 0 ≤ b s) →
      (univ.inf' univ_nonempty (fun a => ∑ s, if erase a s then 0 else b s))^(m+1) ≤
        ∑ v ∈ I, ∏ i, b (v i))
    (leaf : ∀ v ∈ I, ∑ x, q x * ∏ i, D (v i) x ≤ G)
    (T : ℕ) (out : W → S) (B : ℕ → ℝ) :
    let P := fun s x => q x * D s x
    (∀ j < T, eraseBudget d q h P H erase (j+1) (B (j+1))) →
    ∑ s, massOf d (P s) 0 T h (fun l => out (l T).1 = s) ≤
      H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        (Fintype.card S * intervalFactor G H (Fintype.card W) (j+1) m + ((j+1:ℕ):ℝ)*B (j+1)) := by sorry
end Interval
section OneRow
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {W : Type} [Fintype W] {n k a r M : ℕ}
/-- Expectation over program fibers. -/ def programMean (ν : Measure Ω) (v : Ω → I) (g : I → ℝ) := ∑ i, ν.real {c | v c = i} * g i
/-- Finite program alphabet for fixed dimensions and finite state type. -/ abbrev programFinite : Fintype (Program n k a r W) :=
  let _ : Fintype (W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin r → W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin a → Fin r → W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin a → W → W) := inferInstance
  let _ : Fintype (W → Support n k) := inferInstance
  inferInstanceAs (Fintype (W × (Fin a → Fin r → W → Cube n → Bool → W) × (Fin a → W → W) × (W → Support n k)))
attribute [local instance] programFinite
/-- Proposition 7. Mean success bound for every positive integral moment order b. -/
theorem randomized_one_row (ν : Measure Ω) [IsProbabilityMeasure ν]
    (v : Ω → Program n k a r W) (hv : ∀ i, MeasurableSet {c | v c = i})
    (width : Fintype.card W ≤ 2^M) (kn : k ≤ n) (b : ℕ) (hb : 0 < b) :
    programMean ν v average ≤ 1/(n.choose k:ℝ) +
      √(((2:ℕ):ℝ)*(a*r:ℕ)*((2*b-1)^k * ((2:ℕ):ℝ)^((M:ℝ)/b)) / n.choose k) := by sorry
end OneRow
section Polynomials
variable {n d r : ℕ} {W : Type}
/-- Set of coordinates. -/ abbrev Mask (n : ℕ) := Finset (Fin n)
/-- Square-free term of degree at most d. -/ abbrev Monomial (n d : ℕ) := {s : Mask n // s.card ≤ d}
/-- Terms with coefficient one. -/ abbrev Coeff (n d : ℕ) := Finset (Monomial n d)
/-- Number of possible terms. -/ def dimPoly (n d : ℕ) := ∑ i ∈ range (d+1), n.choose i
/-- Sign of the binary evaluation. -/ def signEval (f : Coeff n d) (x : Mask n) :=
  ∏ s ∈ f, if s.val ⊆ x then (-1:ℝ) else 1
/-- Mean sign on the uniform cube. -/ def polyBias (f : Coeff n d) :=
  (∑ x, signEval f x) / ((2:ℕ):ℝ)^n
/-- Reciprocal bias exponent for degree d+1. -/ def degreeFactor (d : ℕ) := (d+2) * 256^(d+1) * d^d
/-- Input and label bit. -/ abbrev PolyRow (n : ℕ) := Mask n × Bool
/-- Uniform row with fair label. -/ def polyFair (_ : PolyRow n) := 1 / (((2:ℕ):ℝ)^n * ((2:ℕ):ℝ))
/-- Turn a bit into a sign. -/ def labelSign (b : Bool) : ℝ := if b then -1 else 1
/-- Twice the match indicator. -/ def polyRatio (f : Coeff n d) (a : PolyRow n) := 1 + labelSign a.2 * signEval f a.1
/-- True labeled row mass. -/ def polyWeight (f : Coeff n d) (a : PolyRow n) := polyFair a * polyRatio f a
/-- Mean exact recovery probability under uniform coefficients. -/
def polySuccess (edge : StreamEdge W (PolyRow n)) (root : W) (T : ℕ) (out : W → Coeff n d) :=
  (∑ f, massOf edge (polyWeight f) 0 T (seed _ root) (fun l => out (l T).1 = f)) / ((2:ℕ):ℝ)^dimPoly n d
/-- Space constant for degree d+1. -/ def memoryConstant (d : ℕ) := 65536*256*degreeFactor d
/-- Start, T transitions and decoder. -/ abbrev PolyProgram (n d T : ℕ) (W : Type) :=
  W × (Fin T → W → PolyRow n → W) × (W → Coeff n d)
/-- Buffer of r labeled rows. -/ abbrev Tape (n r : ℕ) := Fin r → PolyRow n
/-- Save row t if in range. -/ def writeRow (n r : ℕ) : StreamEdge (Tape n r) (PolyRow n) := fun t z x => if ht : t < r then Function.update z ⟨t,ht⟩ x else z
/-- Exact label bit. -/ def polyLabel (f : Coeff n d) (x : Mask n) := decide (signEval f x = -1)
/-- Prefix agrees with f. -/ def compatible (f : Coeff n d) (t : ℕ) (z : Tape n r) := ∀ j : Fin r, j.val < t → polyLabel f (z j).1 = (z j).2
/-- Consistent choice, else zero. -/ def readTape (n d r : ℕ) (z : Tape n r) := if h : ∃ f : Coeff n d, compatible f r z then Classical.choose h else ∅
end Polynomials
variable {W : Type} [Fintype W] {n T : ℕ}
/-- Success for T steps, then idle. -/ def finiteSuccess {d : ℕ} (P : PolyProgram n d T W) :=
  polySuccess (fun j => if h : j < T then P.2.1 ⟨j,h⟩ else fun w _ => w) P.1 T P.2.2
/-- Appendix A (18). Few polynomials have large absolute bias at fixed positive degree. -/
theorem polynomial_bias (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (#{f : Coeff n (d+1) | 1 < ((2:ℕ):ℝ)^((n:ℝ)/((256:ℕ):ℝ)) * |polyBias f|}:ℝ) *
        ((2:ℕ):ℝ)^((dimPoly n (d+1):ℝ)/degreeFactor d) ≤ ((2:ℕ):ℝ)^dimPoly n (d+1) := by sorry
/-- Appendix A (17). Counting and the space or sample lower bound under randomization. -/
theorem random_polynomial_tradeoff (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] (M T : ℕ), Fintype.card W ≤ 2^M →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (v : Ω → PolyProgram n (d+1) T W), (∀ i, MeasurableSet {c | v c = i}) →
      ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ programMean ν v finiteSuccess →
      dimPoly n (d+1) ≤ T ∧
      (n*dimPoly n (d+1) < memoryConstant d * M ∨ ((2:ℕ):ℝ)^((n:ℝ)/((65536:ℕ):ℝ)) < T) := by sorry
/-- Appendix A. Buffering with the manuscript's exact row count. -/
theorem appendix_rows (n d : ℕ) :
    let D := dimPoly n d
    let r := ⌈((2:ℕ):ℝ)^d*(D*log ((2:ℕ):ℝ)+log ((4:ℕ):ℝ))⌉₊
    Fintype.card (Tape n r) = 2^(r*(n+1)) ∧
      ∀ f : Coeff n d, ((3:ℕ):ℝ)/((4:ℕ):ℝ) ≤ massOf (writeRow n r) (polyWeight f) 0 r (seed _ default)
        (fun l => readTape n d r (l r).1 = f) := by sorry
/-- Appendix A. A buffer using linearly many samples in the dimension at fixed degree. -/
theorem polynomial_linear (n d : ℕ) (hn : 0 < n) :
    let D := dimPoly n (d+1)
    ∃ (W : Type) (_ : Fintype W) (edge : StreamEdge W (PolyRow n))
      (root : W) (out : W → Coeff n (d+1)) (t : ℕ),
      Fintype.card W ≤ 2^(6*2^(d+1)*n*D) ∧ D ≤ t ∧ t ≤ 3*2^(d+1)*D ∧
      ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ polySuccess edge root t out ∧
      ∀ f, ((3:ℕ):ℝ)/((4:ℕ):ℝ) ≤ massOf edge (polyWeight f) 0 t (seed _ root) (fun l => out (l t).1 = f) := by sorry
end SparseParity

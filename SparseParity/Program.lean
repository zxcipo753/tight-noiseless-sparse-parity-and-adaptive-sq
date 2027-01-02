module
public import SparseParity.Blocks
@[expose] public section
noncomputable section
open Finset
namespace SparseParity

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Sample (n a r : ℕ) := Fin a → Fin r → Cube n
abbrev Layer (a r : ℕ) := Fin a → Fin r → Bool
abbrev Support (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

variable {n k a r : ℕ} {W C : Type}

theorem support_card (n k : ℕ) : Fintype.card (Support n k) = n.choose k := by
  simp [Support]

theorem weight (s : Support n k) : s.val.card = k := (mem_powersetCard.mp s.property).2

def parity (s : Support n k) (x : Cube n) := decide (walsh s.val x = -1)

theorem parity_sign (s : Support n k) (x : Cube n) :
    walsh s.val x = if parity s x then -1 else 1 := by
  have e := walsh_sign s.val x
  by_cases h : walsh s.val x = -1
  · simp [parity,h]
  · have : walsh s.val x = 1 := by
      have z : (walsh s.val x - 1)*(walsh s.val x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp z with a|a
      · linarith
      · exact False.elim (h (by linarith))
    simp [parity,this]

def labels (s : Support n k) (x : Sample n a r) : Layer a r := fun i j => parity s (x i j)

/-- Start, layer-specific labeled edges, block-end relabeling, output.
The relabeling is composed with the last edge, and sees only its state. -/
abbrev Program (n k a r : ℕ) (W : Type) :=
  W × (Fin a → Fin r → W → Cube n → Bool → W) × (Fin a → W → W) × (W → Support n k)

def runBlock (P : Program n k a r W) (x : Sample n a r) (y : Layer a r)
    (w : W) (i : Fin a) : W :=
  P.2.2.1 i ((List.finRange r).foldl (fun v j => P.2.1 i j v (x i j) (y i j)) w)

def leaf (P : Program n k a r W) (x : Sample n a r) (y : Layer a r) : W :=
  (List.finRange a).foldl (runBlock P x y) P.1

def predict (P : Program n k a r W) (x : Sample n a r) (s : Support n k) :=
  P.2.2.2 (leaf P x (labels s x))

def identify (P : Program n k a r W) (s : Support n k) : ℝ :=
  (#{x | predict P x s = s} : ℝ) / Fintype.card (Sample n a r)

def average (P : Program n k a r W) : ℝ :=
  (∑ s, identify P s) / n.choose k

theorem path_count [Fintype W] (P : Program n k a r W) (x : Sample n a r) :
    #{s | predict P x s = s} ≤ min (2^(a*r)) (Fintype.card W) := by
  let f := fun (s : Support n k) => labels s x
  let good := univ.filter fun s => predict P x s = s
  have h (i) (hi : i ∈ good) := (mem_filter.mp hi).2
  apply le_min
  · have e : Fintype.card (Layer a r) = 2^(a*r) := by
      simp [Layer,← pow_mul, Nat.mul_comm]
    rw [← e, ← card_univ]
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact (h i hi).symm.trans ((congrArg (P.2.2.2 ∘ leaf P x) eq).trans (h j hj))
  · rw [← card_univ]
    apply card_le_card_of_injOn (leaf P x ∘ f) (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact (h i hi).symm.trans ((congrArg P.2.2.2 eq).trans (h j hj))

theorem counting_lower [Fintype W] (P : Program n k a r W) :
    average P ≤ (min (2^(a*r)) (Fintype.card W) : ℕ) / (n.choose k : ℝ) := by
  unfold average identify
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Sample n a r))]
  simp_rw [← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : Sample n a r, (↑(min (2^(a*r)) (Fintype.card W) : ℕ) : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [sum_boole]
      exact_mod_cast path_count P x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem random_counting [Fintype W] [Fintype C] (P : C → Program n k a r W)
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (mass : ∑ c, p c = 1)
    (hk : k ≤ n) (success : 2/3 ≤ ∑ c, p c * average (P c)) :
    2 * n.choose k ≤ 3 * min (2^(a*r)) (Fintype.card W) := by
  have e := success.trans (sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (counting_lower (P c)) (hp c))
  rw [← sum_mul,mass,one_mul,le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk :
    (0:ℝ) < n.choose k)] at e
  exact_mod_cast (show (2:ℝ)*n.choose k ≤ 3*(↑(min (2^(a*r)) (Fintype.card W) : ℕ) : ℝ)
    by linarith)

theorem failure_to_success (P : Program n k a r W) (s : Support n k) (d : ℕ)
    (err : #{x | predict P x s ≠ s} * 2^r ≤ d * Fintype.card (Sample n a r)) :
    1 - d / (2:ℝ)^r ≤ identify P s := by
  have h := card_filter_add_card_filter_not (s := univ) (fun x => predict P x s = s)
  rw [card_univ] at h
  unfold identify
  rw [le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Sample n a r))]
  field_simp
  have e : Fintype.card (Sample n a r)*2^r ≤
      #{x | predict P x s = s} * 2^r + d * Fintype.card (Sample n a r) := by
    conv_lhs => rw [← h,add_mul]
    exact Nat.add_le_add_left err _
  have z : (Fintype.card (Sample n a r):ℝ)*2^r ≤
      (#{x | predict P x s = s}:ℝ) * 2^r + d * Fintype.card (Sample n a r) := by exact_mod_cast e
  linarith

end SparseParity

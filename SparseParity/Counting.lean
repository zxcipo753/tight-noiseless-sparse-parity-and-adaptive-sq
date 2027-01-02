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

variable {S W : Type}

/-- Fixed matrix and coins. The state can also be a one-way message. -/
theorem transcript_width [DecidableEq S] [Fintype W] (s : Finset S) (t : ℕ)
    (labels : S → Fin t → Bool) (run : (Fin t → Bool) → W) (out : W → S) :
    #{i ∈ s | out (run (labels i)) = i} ≤ min (2^t) (Fintype.card W) := by
  let a := s.filter fun i => out (run (labels i)) = i
  have h (i) (hi : i ∈ a) := (mem_filter.mp hi).2
  apply le_min
  · have e : Fintype.card (Fin t → Bool) = 2^t := by simp
    rw [← e, ← card_univ]
    apply card_le_card_of_injOn labels (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact (h i hi).symm.trans ((congrArg (out ∘ run) eq).trans (h j hj))
  · rw [← card_univ]
    apply card_le_card_of_injOn (run ∘ labels) (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact (h i hi).symm.trans ((congrArg out eq).trans (h j hj))

theorem incidence (n k h : ℕ) (hk : h ≤ k) :
    n.choose k * k.choose h = n.choose h * (n-h).choose (k-h) :=
  Nat.choose_mul hk

theorem uniform_count {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] (r : ℕ) :
    #{x : Fin r → X | ∀ i, p (x i)} = #{x : X | p x} ^ r := by
  let e : {x : Fin r → X // ∀ i, p (x i)} ≃ (Fin r → {x : X // p x}) :=
    ⟨fun x i => ⟨x.val i, x.property i⟩, fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩,
      by intro; rfl, by intro; rfl⟩
  simpa [Fintype.card_fun, Fintype.card_subtype] using Fintype.card_congr e

/-- Exact finite probabilistic method, with replacement. -/
theorem cover {X : Type} [Fintype X] [DecidableEq X] (s : Finset S)
    (contains : S → X → Prop) [∀ i x, Decidable (contains i x)] (d a : ℕ)
    (miss : ∀ i ∈ s, #{x : X | ¬ contains i x} ≤ d)
    (budget : s.card * d^a < Fintype.card X ^ a) :
    ∃ x : Fin a → X, ∀ i ∈ s, ∃ j, contains i (x j) := by
  let bad := fun i => univ.filter fun x : Fin a → X => ∀ j, ¬ contains i (x j)
  have h : (s.biUnion bad).card < (univ : Finset (Fin a → X)).card := calc
    _ ≤ ∑ i ∈ s, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, d^a := sum_le_sum fun i hi => by
      dsimp [bad]
      rw [uniform_count (fun x => ¬ contains i x)]
      exact Nat.pow_le_pow_left (miss i hi) _
    _ < _ := by simpa [Fintype.card_fun] using budget
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨x, fun i hi => ?_⟩
  by_contra! hn
  exact hx (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)

variable {n : ℕ}

def walsh (s : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ s, if x i then (-1 : ℝ) else 1

def flip (i : Fin n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

theorem flip_twice (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases hj : j = i <;> simp [flip, hj]

theorem flip_out (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) (x : Fin n → Bool) :
    walsh s (flip i x) = walsh s x := by
  apply prod_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [flip, h]

theorem flip_in (i : Fin n) (s : Finset (Fin n)) (hi : i ∈ s) (x : Fin n → Bool) :
    walsh s (flip i x) = -walsh s x := by
  have h (y) : walsh s y = walsh (s.erase i) y * (if y i then -1 else 1) :=
    (prod_erase_mul s (fun j => if y j then (-1 : ℝ) else 1) hi).symm
  rw [h, h x, flip_out i _ (notMem_erase _ _)]
  cases he : x i <;> simp [flip, he]

theorem walsh_sign (s : Finset (Fin n)) (x : Fin n → Bool) : walsh s x ^ 2 = 1 := by
  unfold walsh
  rw [← prod_pow]
  exact prod_eq_one fun i _ => by cases x i <;> norm_num

theorem separating_flip (s t : Finset (Fin n)) (hne : s ≠ t) :
    ∃ i, ∀ x, walsh s (flip i x) * walsh t (flip i x) = -(walsh s x * walsh t x) := by
  have hm : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, fun x => ?_⟩
  by_cases h : i ∈ s
  · have ht : i ∉ t := fun a => hi (iff_of_true h a)
    rw [flip_in i s h, flip_out i t ht, neg_mul]
  · have ht : i ∈ t := by by_contra a; exact hi (iff_of_false h a)
    rw [flip_in i t ht, flip_out i s h, mul_neg]

theorem walsh_orthogonal (s t : Finset (Fin n)) (hne : s ≠ t) :
    ∑ x, walsh s x * walsh t x = 0 := by
  obtain ⟨i, hi⟩ := separating_flip s t hne
  have e := Fintype.sum_equiv (flip_twice i).toPerm
    (fun x => -(walsh s x * walsh t x)) (fun x => walsh s x * walsh t x)
    (fun x => (hi x).symm)
  rw [sum_neg_distrib] at e
  linarith

theorem collision (s t : Finset (Fin n)) (hne : s ≠ t) (r : ℕ) :
    #{x : Fin r → Fin n → Bool | ∀ j, walsh s (x j) = walsh t (x j)} * 2^r =
      (2^n)^r := by
  have point (x) : (if walsh s x = walsh t x then (1 : ℝ) else 0) * 2 =
      1 + walsh s x * walsh t x := by
    have a := walsh_sign s x
    have b := walsh_sign t x
    split
    · rename_i he; rw [he]; nlinarith
    · rename_i he
      have l := mul_eq_zero.mp (show (walsh s x - walsh t x)*(walsh s x + walsh t x) = 0 by nlinarith)
      have := l.resolve_left (sub_ne_zero.mpr he)
      nlinarith
  have e := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  rw [← sum_mul, sum_boole, sum_add_distrib, walsh_orthogonal s t hne] at e
  have k : #{x | walsh s x = walsh t x} * 2 = 2^n := by
    simp at e
    exact_mod_cast e
  rw [uniform_count (fun x => walsh s x = walsh t x), ← mul_pow, k]

/-- Blocks may overlap. Each false candidate is tested on its own block. -/
theorem block_error {Ω I : Type} [Fintype Ω] [DecidableEq Ω]
    (tests : Finset I) (bad : I → Finset Ω) (wrong : Finset Ω) (r : ℕ)
    (sound : wrong ⊆ tests.biUnion bad)
    (each : ∀ i ∈ tests, (bad i).card * 2^r ≤ Fintype.card Ω) :
    wrong.card * 2^r ≤ tests.card * Fintype.card Ω := by
  calc
    _ ≤ (∑ i ∈ tests, (bad i).card) * 2^r :=
      Nat.mul_le_mul_right _ ((card_le_card sound).trans card_biUnion_le)
    _ = ∑ i ∈ tests, (bad i).card * 2^r := sum_mul ..
    _ ≤ ∑ _i ∈ tests, Fintype.card Ω := sum_le_sum each
    _ = _ := by simp

theorem buffer_width (N r b M : ℕ)
    (answers : N ≤ 2^M) (rows : r*(b+1) ≤ M) :
    Fintype.card (Fin N ⊕ (Fin r → Fin (b+1) → Bool)) ≤ 2^(M+1) := by
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ← pow_mul, mul_comm (b+1) r]
  rw [pow_succ 2 M]
  have h : (2:ℕ)^(r*(b+1)) ≤ 2^M := Nat.pow_le_pow_right (by decide) rows
  omega

theorem pivot_count {X : Type} [DecidableEq X] (v : Finset S) (p : S → Finset X)
    (coords : Finset X) (h : ℕ) (hp : ∀ i ∈ v, p i ⊆ coords)
    (hinj : Set.InjOn p ↑v) :
    #{i ∈ v | (p i).card < h} ≤ ∑ d ∈ range h, coords.card.choose d := by
  have hsub : Set.MapsTo p ↑(v.filter fun i => (p i).card < h)
      ↑((range h).biUnion fun d => coords.powersetCard d) := by
    intro i hi
    obtain ⟨hv, hd⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨_, mem_range.mpr hd, mem_powersetCard.mpr ⟨hp i hv, rfl⟩⟩
  exact (card_le_card_of_injOn p hsub (hinj.mono (filter_subset _ _))).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => (card_powersetCard _ _).le))

end SparseParity

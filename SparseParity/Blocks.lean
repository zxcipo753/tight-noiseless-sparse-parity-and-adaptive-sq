module
public import SparseParity.Counting
public import SparseParity.Fourier
@[expose] public section
open Finset
namespace SparseParity

theorem one_coordinate {X : Type} [Fintype X] [DecidableEq X]
    (a : ℕ) (i : Fin a) (s : Finset X) (R : ℕ) (h : s.card*R = Fintype.card X) :
    #{x : Fin a → X | x i ∈ s} * R = Fintype.card (Fin a → X) := by
  let t := fun j : Fin a => if j = i then s else univ
  have e : (univ.filter fun x : Fin a → X => x i ∈ s) = Fintype.piFinset t := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx j
      by_cases hj : j = i <;> simp [t, hj, hx]
    · intro hx; simpa [t] using hx i
  rw [e, Fintype.card_piFinset, Fintype.card_pi]
  have er : R = ∏ j : Fin a, if j = i then R else 1 := by simp
  rw [er, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj, t, h]

/-- Per-truth error for a cover of a by q tests on disjoint batches.
The selection rule may be any consistent choice when one exists. -/
theorem cover_error (a q r n : ℕ) (s : Finset (Fin n))
    (test : Fin a × Fin q → Finset (Fin n)) (covered : ∃ j, test j = s)
    (pick : (Fin a → Fin r → Fin n → Bool) → Fin a × Fin q)
    (accept : ∀ x, (∃ j, ∀ i, walsh (test j) (x j.1 i) = walsh s (x j.1 i)) →
      ∀ i, walsh (test (pick x)) (x (pick x).1 i) = walsh s (x (pick x).1 i)) :
    #{x | test (pick x) ≠ s} * 2^r ≤ a*q * Fintype.card (Fin a → Fin r → Fin n → Bool) := by
  classical
  let rows := fun j => univ.filter fun y : Fin r → Fin n → Bool =>
    ∀ i, walsh (test j) (y i) = walsh s (y i)
  let bad := fun j : Fin a × Fin q => if test j = s then ∅ else
    univ.filter fun x : Fin a → Fin r → Fin n → Bool => x j.1 ∈ rows j
  have size : (univ : Finset (Fin a × Fin q)).card = a*q := by simp
  rw [← size]
  apply block_error _ bad
  · intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨j,hj⟩ := covered
    have e := accept x ⟨j, by simp [hj]⟩
    apply mem_biUnion.mpr
    refine ⟨pick x, mem_univ _, ?_⟩
    simp [bad, h, rows, e]
  · intro j _
    by_cases h : test j = s
    · simp [bad, h]
    · simp only [bad, h, ↓reduceIte]
      apply le_of_eq
      apply one_coordinate
      simpa [rows] using collision (test j) s h r

/-- Positive half of the RMS estimate for the fresh signed increment. -/
theorem positive_rms {X : Type} (s : Finset X) (q b : X → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (total : ∑ i ∈ s, q i = 1)
    (center : ∑ i ∈ s, q i*b i = 0) :
    (2 * ∑ i ∈ s, q i * max (b i) 0)^2 ≤ ∑ i ∈ s, q i * b i^2 := by
  have e : 2 * ∑ i ∈ s, q i * max (b i) 0 = ∑ i ∈ s, q i * |b i| := by
    conv_rhs => rw [← add_zero (∑ i ∈ s, q i * |b i|), ← center, ← sum_add_distrib]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (b i) with hi|hi
    · rw [max_eq_left hi, abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, abs_of_nonpos hi]; ring
  rw [e]
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (q i))
    (fun i => Real.sqrt (q i) * |b i|)
  simp only [← mul_assoc, ← sq, mul_pow, sq_abs] at h
  have eq (f : X → ℝ) :
      ∑ i ∈ s, Real.sqrt (q i)^2 * f i = ∑ i ∈ s, q i * f i :=
    sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hq i hi)]
  have hq' : ∑ i ∈ s, Real.sqrt (q i)^2 = 1 :=
    (sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)).trans total
  rw [eq, hq', eq, one_mul] at h
  exact h

/-- The energy of a Walsh sum with arbitrary weights, before division
by the size of the cube. -/
theorem walsh_energy (n : ℕ) (s : Finset (Finset (Fin n))) (b : Finset (Fin n) → ℝ) :
    ∑ x, (∑ i ∈ s, b i * walsh i x)^2 = (2:ℝ)^n * ∑ i ∈ s, b i^2 := by
  have e (x : Fin n → Bool) : (∑ i ∈ s, b i * walsh i x)^2 =
      ∑ i ∈ s, ∑ j ∈ s, b i * b j * (walsh i x * walsh j x) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem i hi (fun j _ hj => by rw [walsh_orthogonal i j hj.symm, mul_zero])]
  simp_rw [← sq, walsh_sign]
  simp; ring

end SparseParity

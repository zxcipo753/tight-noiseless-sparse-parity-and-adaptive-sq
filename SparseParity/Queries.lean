module
public import SparseParity.Fourier
@[expose] public section
open Finset
namespace SparseParity

variable {X I J : Type} [Fintype X]

theorem bounded_design (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f : I → X → ℝ) (s : Finset I) (unit : ∀ i ∈ s, corr μ (f i) (f i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → corr μ (f i) (f j) = 0)
    (t : Finset J) (a : J → X → ℝ) (w : J → ℝ) (hw : ∀ i x, a i x ^ 2 ≤ w i)
    (hn : ∀ i, 0 ≤ w i) (δ : ℝ) (hd : 0 ≤ δ) :
    ∃ (σ : J → ℝ) (g : X → ℝ) (bad : Finset I), (∀ j, |σ j| = 1) ∧
      (∀ x, |g x| ≤ 1) ∧ (bad.card : ℝ)*δ^2 ≤ 3*(∑ j ∈ t, w j)^2 ∧
      ∀ i ∈ s, i ∉ bad →
        |(∑ j ∈ t, σ j * corr μ (a j) (f i)) - corr μ g (f i)| ≤ δ := by
  obtain ⟨σ, hs, hu⟩ := signing μ pos a w hw hn t (fun _ => 0)
  let u := fun x => ∑ j ∈ t, σ j * a j x
  let bad := s.filter fun i => δ < |corr μ u (f i) - corr μ (clip ∘ u) (f i)|
  refine ⟨σ, clip ∘ u, bad, hs, ?_, ?_, ?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · refine (clipping_loss μ pos f s unit orth u δ hd).trans ?_
    simpa [potential, ← sum_mul, mass, u] using hu
  · intro i hi h
    have eq : corr μ u (f i) = ∑ j ∈ t, σ j * corr μ (a j) (f i) := by
      unfold corr u
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
    rw [← eq]
    exact le_of_not_gt (fun e => h (mem_filter.mpr ⟨hi, e⟩))

theorem grid_window (s : Finset ℕ) (d r τ : ℝ) (hd : 0 < d) (ht : 0 ≤ τ)
    (close : ∀ i ∈ s, |(i:ℝ)*d - r| ≤ 2*τ) :
    (s.card : ℝ) ≤ 1 + 4*τ/d := by
  rcases s.eq_empty_or_nonempty with e|e
  · rw [e, card_empty, Nat.cast_zero]; positivity
  have h := card_le_card (show s ⊆ Icc (s.min' e) (s.max' e) by
    intro i hi
    exact mem_Icc.mpr ⟨min'_le s _ hi, le_max' s _ hi⟩)
  rw [Nat.card_Icc] at h
  have h' : (s.card : ℝ) + s.min' e ≤ (s.max' e : ℝ) + 1 := by
    have := min'_le s _ (max'_mem s e)
    exact_mod_cast (show s.card + s.min' e ≤ s.max' e + 1 by omega)
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  nlinarith [abs_le.mp (close _ (min'_mem s e)), abs_le.mp (close _ (max'_mem s e))]

/-- Indices are the ranks of surviving candidates. -/
theorem grid_query (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f : ℕ → X → ℝ) (s : Finset ℕ)
    (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i ∈ s, corr μ (f i) (f i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → corr μ (f i) (f j) = 0)
    (d τ : ℝ) (hd : 0 < d) (ht : 0 < τ) :
    ∃ g : X → ℝ, (∀ x, |g x| ≤ 1) ∧ ∀ r : ℝ,
      (#{i ∈ s | (|corr μ g (f i) - r| ≤ τ)} : ℝ) ≤
      1 + 4*τ/d + 3*(∑ i ∈ s, ((i:ℝ)*d)^2)^2/τ^2 := by
  let a := fun (i : ℕ) (x : X) => ((i:ℝ)*d) * f i x
  have hw (i : ℕ) (x : X) : a i x ^ 2 ≤ ((i:ℝ)*d)^2 := by
    unfold a
    rw [mul_pow, ← sq_abs (f i x), sign, one_pow, mul_one]
  obtain ⟨σ, g, bad, hs, hg, hb, he⟩ := bounded_design μ pos mass f s unit orth s a
    (fun i => ((i:ℝ)*d)^2) hw (fun _ => sq_nonneg _) τ ht.le
  refine ⟨g, hg, fun r => ?_⟩
  let keep := s.filter fun i => |corr μ g (f i) - r| ≤ τ
  have window : ∀ i ∈ keep \ bad, |(i:ℝ)*d - (|r|)| ≤ 2*τ := by
    intro i hi
    obtain ⟨hi', hn⟩ := mem_sdiff.mp hi
    obtain ⟨his, hr⟩ := mem_filter.mp hi'
    have hc := he i his hn
    have e (j : ℕ) : corr μ (a j) (f i) = ((j:ℝ)*d) * corr μ (f j) (f i) := by
      unfold corr a
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_eq_single_of_mem i his (fun j hj' hj => by rw [e, orth j hj' i his hj, mul_zero, mul_zero]),
      e, unit i his, mul_one] at hc
    have l := abs_sub_abs_le_abs_sub (σ i * ((i:ℝ)*d)) r
    have h' := abs_sub_abs_le_abs_sub r (σ i * ((i:ℝ)*d))
    rw [abs_mul, hs, one_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*d)] at l h'
    rw [abs_sub_comm r] at h'
    have h₂ := abs_sub_le (σ i * ((i:ℝ)*d)) (corr μ g (f i)) r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have n : (keep.card : ℝ) ≤ ((keep \ bad).card : ℝ) + bad.card := by
    exact_mod_cast (show keep.card ≤ (keep \ bad).card + bad.card from
      (card_le_card (show keep ⊆ (keep \ bad) ∪ bad by
        intro i hi
        by_cases h : i ∈ bad
        · exact mem_union.mpr (.inr h)
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,h⟩)))).trans (card_union_le _ _))
  exact n.trans (add_le_add (grid_window _ _ _ _ hd ht.le window)
    ((le_div_iff₀ (by positivity : 0 < τ^2)).mpr hb))

/-- A balanced query eliminates at least half as many candidates as
there are pairs, even when the reply is chosen adversarially. -/
theorem paired_query [Fintype J] [DecidableEq J]
    (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f : J × Bool → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0)
    (τ : ℝ) (ht : 0 < τ) (small : (Fintype.card J : ℝ)*τ^2 ≤ 1/16384) :
    ∃ g : X → ℝ, (∀ x, |g x| ≤ 1) ∧ ∀ r : ℝ,
      Fintype.card J ≤ 2 * #{i | τ < |corr μ g (f i) - r|} := by
  let a := fun (j : J) (x : X) => 4*τ*(f (j,true) x - f (j,false) x)
  have hw (j : J) (x : X) : a j x ^ 2 ≤ 64*τ^2 := by
    unfold a
    have e : |f (j,true) x - f (j,false) x| ≤ 2 := by
      linarith [abs_sub (f (j,true) x) (f (j,false) x), sign (j,true) x, sign (j,false) x]
    have h := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg τ)]
  obtain ⟨σ, g, bad, hs, hg, hb, he⟩ := bounded_design μ pos mass f univ
    (fun i _ => unit i) (fun i _ j _ => orth i j) univ a (fun _ => 64*τ^2)
    hw (fun _ => by positivity) (2*τ) (by positivity)
  have loss : 2*bad.card ≤ Fintype.card J := by
    simp only [sum_const, card_univ, nsmul_eq_mul] at hb
    have e : 2*(bad.card:ℝ) ≤ Fintype.card J := by
      apply le_of_mul_le_mul_right _ (show 0 < τ^2 by positivity)
      have hn := mul_le_mul_of_nonneg_right small
        (show 0 ≤ (Fintype.card J:ℝ)*τ^2 by positivity)
      nlinarith [show 0 ≤ (Fintype.card J:ℝ)*τ^2 by positivity]
    exact_mod_cast e
  refine ⟨g, hg, fun r => ?_⟩
  let out := univ.filter fun i => τ < |corr μ g (f i) - r|
  have lin (j : J) (i : J × Bool) : corr μ (a j) (f i) =
      4*τ*(corr μ (f (j,true)) (f i) - corr μ (f (j,false)) (f i)) := by
    unfold corr a
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have approx (j : J) (b : Bool) (hn : (j,b) ∉ bad) (ho : (j,b) ∉ out) :
      |σ j * (4*τ*(if b then 1 else -1)) - r| ≤ 3*τ := by
    have h := he (j,b) (mem_univ _) hn
    have hz (k : J) (_ : k ∈ (univ : Finset J)) (ne : k ≠ j) :
        σ k * corr μ (a k) (f (j,b)) = 0 := by
      rw [lin, orth _ _ (by simp [ne]), orth _ _ (by simp [ne])]
      ring
    have e : corr μ (a j) (f (j,b)) = 4*τ*(if b then 1 else -1) := by
      rw [lin]
      cases b <;> simp [unit, orth (j,true) (j,false) (by simp), orth (j,false) (j,true) (by simp)]
    rw [sum_eq_single_of_mem j (mem_univ _) hz, e] at h
    have h' : |corr μ g (f (j,b)) - r| ≤ τ :=
      le_of_not_gt fun l => ho (mem_filter.mpr ⟨mem_univ _, l⟩)
    exact (abs_sub_le _ (corr μ g (f (j,b))) _).trans (by linarith)
  have sub : (univ : Finset J) ⊆ (bad ∪ out).image Prod.fst := by
    intro j _
    by_contra h
    have hh (b : Bool) : (j,b) ∉ bad ∧ (j,b) ∉ out := by
      have h' : (j,b) ∉ bad ∪ out := fun e => h (mem_image.mpr ⟨_,e,rfl⟩)
      simpa using h'
    have p := abs_le.mp (approx j true (hh true).1 (hh true).2)
    have m := abs_le.mp (approx j false (hh false).1 (hh false).2)
    norm_num at p m
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (hs j) with l|l <;>
      rw [l] at p m <;> linarith
  have h := (card_le_card sub).trans (card_image_le.trans (card_union_le bad out))
  rw [card_univ] at h
  change Fintype.card J ≤ 2*out.card
  omega

end SparseParity

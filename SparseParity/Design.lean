module
public import SparseParity.Oracle
@[expose] public section
noncomputable section
open Finset Real
namespace SparseParity

variable {X I : Type} [Fintype X] [Nonempty I]

def askSign (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1) : Query X :=
  ⟨fun x y => g x * y, fun x y hy => by rw [abs_mul, hy, mul_one]; exact hg x⟩

theorem ask_corr (μ g f : X → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    exactAnswer μ f (askSign g hg) = corr μ g f := by
  simp [exactAnswer, askSign, corr, mul_assoc]

def survivors (μ : X → ℝ) (f : I → X → ℝ) (s : Finset I) (τ : ℝ) (ψ : Query X) (r : ℝ) :=
  s.filter fun i => |exactAnswer μ (f i) ψ - r| ≤ τ

variable (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0)

include sign unit orth in
omit [Nonempty I] in
theorem single_drop (s : Finset I) (hs : 2 ≤ s.card) (τ : ℝ) (ht : τ < 1/2) :
    ∃ ψ, ∀ r, (survivors μ f s τ ψ r).card < s.card := by
  classical
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp hs
  refine ⟨askSign (f i) (fun x => (sign i x).le), fun r => card_lt_card ⟨filter_subset _ _, ?_⟩⟩
  intro sub
  have a := (mem_filter.mp (sub hi)).2
  have b := (mem_filter.mp (sub hj)).2
  rw [ask_corr, unit] at a
  rw [ask_corr, orth i j hne] at b
  linarith [abs_le.mp a, abs_le.mp b]

include pos mass sign unit orth in
omit [Nonempty I] in
theorem large_drop (s : Finset I) (hs : 2 ≤ s.card) (τ : ℝ) (ht : 0 < τ) (hh : τ < 1/2)
    (big : 1/τ^2 ≤ 2^40 * (s.card : ℝ)) :
    ∃ ψ, ∀ r, ((survivors μ f s τ ψ r).card : ℝ) + 1/τ^2/2^43 ≤ s.card := by
  classical
  let A := 1/τ^2
  by_cases h : A < 2^42
  · obtain ⟨ψ, hψ⟩ := single_drop μ f sign unit orth s hs τ hh
    refine ⟨ψ, fun r => ?_⟩
    have k : ((survivors μ f s τ ψ r).card : ℝ) + 1 ≤ s.card := by exact_mod_cast hψ r
    unfold A at h
    linarith
  let j := ⌊A/2^41⌋₊
  have lo : A/2^41 < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (j : ℝ) ≤ A/2^41 := Nat.floor_le (by unfold A; positivity)
  change A ≤ _ at big
  have hj : Fintype.card (Fin j × Bool) ≤ s.card := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact_mod_cast (show (j : ℝ)*2 ≤ s.card by linarith)
  let e : (Fin j × Bool) ↪ ↥s :=
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hj)).trans s.equivFin.symm.toEmbedding
  let a (i : Fin j × Bool) := (e i).val
  have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
  have cap : (Fintype.card (Fin j) : ℝ)*τ^2 ≤ 1/16384 := by
    rw [Fintype.card_fin, ← le_div_iff₀ (by positivity : 0 < τ^2)]
    unfold A at hi
    rw [div_right_comm]
    linarith [show (0:ℝ) ≤ 1 / τ^2 by positivity]
  obtain ⟨g, hg, kill⟩ := paired_query μ pos mass (fun i => f (a i))
    (fun i => sign _) (fun i => unit _) (fun i k ne => orth _ _ (inj.ne ne)) τ ht cap
  refine ⟨askSign g hg, fun r => ?_⟩
  let w := survivors μ f s τ (askSign g hg) r
  have sub : w ⊆ s := filter_subset _ _
  have b : #{i | τ < |corr μ g (f (a i)) - r|} ≤ (s \ w).card := by
    apply card_le_card_of_injOn a _ inj.injOn
    intro i hi'
    refine mem_sdiff.mpr ⟨(e i).property, fun hh' => ?_⟩
    have hr := (mem_filter.mp hh').2
    rw [ask_corr] at hr
    exact (not_lt.mpr hr) (mem_filter.mp hi').2
  have l := (kill r).trans (Nat.mul_le_mul_left 2 b)
  rw [Fintype.card_fin, card_sdiff_of_subset sub] at l
  have k := card_le_card sub
  have u : (j : ℝ) + 2*w.card ≤ 2*s.card := by exact_mod_cast (show j+2*w.card ≤ 2*s.card by omega)
  change (w.card : ℝ) + A/2^43 ≤ _
  linarith

include pos mass sign unit orth in
theorem grid_drop (s : Finset I) (hs : 2 ≤ s.card) (τ : ℝ) (ht : 0 < τ) :
    let m : ℝ := s.card
    ∃ ψ, ∀ r, ((survivors μ f s τ ψ r).card : ℝ) ≤ 1 + 7*m*exp (log (m*τ^2)/5) := by
  classical
  intro m
  have hm : 0 < m := by unfold m; exact_mod_cast (show 0 < s.card by omega)
  let w := exp (log (m*τ^2)/5)
  have hw : 0 < w := exp_pos _
  have pow : w^5 = m*τ^2 := by
    unfold w
    rw [← exp_nat_mul, show (↑(5:ℕ) : ℝ)*(log (m*τ^2)/5) = log (m*τ^2) by push_cast; ring,
        exp_log (by positivity)]
  let d := τ/(m*w)
  have hd : 0 < d := by unfold d; positivity
  let a (i : ℕ) := if hi : i < s.card then (s.equivFin.symm ⟨i,hi⟩).val else Classical.arbitrary I
  have inj : Set.InjOn a ↑(range s.card) := by
    intro i hi j hj eq
    simp only [a, dite_eq_left (mem_range.mp hi), dite_eq_left (mem_range.mp hj)] at eq
    exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext eq))
  obtain ⟨g,hg,bound⟩ := grid_query μ pos mass (fun i => f (a i)) (range s.card)
    (fun i => sign _) (fun i _ => unit _) (fun i hi j hj ne => orth _ _
      (fun eq => ne (inj hi hj eq))) d τ hd ht
  refine ⟨askSign g hg, fun r => ?_⟩
  let u := survivors μ f s τ (askSign g hg) r
  let rank (i : I) := if hi : i ∈ s then (s.equivFin ⟨i,hi⟩).val else s.card
  have mem (i) (hi : i ∈ u) : rank i ∈ range s.card ∧ a (rank i) = i := by
    have his := (mem_filter.mp hi).1
    simp [rank, his, a]
  have n : u.card ≤ #{i ∈ range s.card | |corr μ g (f (a i)) - r| ≤ τ} := by
    apply card_le_card_of_injOn rank
    · intro i hi
      have l := (mem_filter.mp hi).2
      rw [ask_corr] at l
      exact mem_filter.mpr ⟨(mem i hi).1, by rwa [(mem i hi).2]⟩
    · intro i hi j hj eq
      exact (mem i hi).2.symm.trans ((congrArg a eq).trans (mem j hj).2)
  have sumBound : ∑ i ∈ range s.card, ((i:ℝ)*d)^2 ≤ m*(m*d)^2 := by
    have e := sum_le_sum (s := range s.card) (fun i hi =>
      pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)*d)
        (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ m by unfold m; exact_mod_cast
          (mem_range.mp hi).le) hd.le) 2)
    simpa only [sum_const, card_range, nsmul_eq_mul] using e
  refine (Nat.cast_le.mpr n).trans ((bound r).trans ?_)
  have loss := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sumBound 2)
      (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg τ)
  have l : 3*(m*(m*d)^2)^2/τ^2 = 3*m*w := by
    unfold d
    field_simp
    nlinarith [pow]
  have v : 4*τ/d = 4*m*w := by unfold d; field_simp
  change _ ≤ 1+7*m*w
  linarith

end SparseParity

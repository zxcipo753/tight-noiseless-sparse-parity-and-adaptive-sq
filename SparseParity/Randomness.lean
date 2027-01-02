module
public import SparseParity.Optimum
public import SparseParity.PolyTradeoff
public import SparseParity.PolyCounting
public import SparseParity.Complexity
public import SparseParity.Endpoints
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace SparseParity

variable {I Ω X : Type} [Fintype I] [MeasurableSpace Ω]

theorem law_fibers (ν : Measure Ω) [IsProbabilityMeasure ν] (v : Ω → I)
    (hv : ∀ i, MeasurableSet {c | v c = i}) (E : I → Prop) :
    (∑ i, if E i then ν.real {c | v c = i} else 0) = ν.real {c | E (v c)} := by
  rw [← sum_filter]
  have eq := sum_measureReal_preimage_singleton (μ := ν) (f := v)
    (univ.filter E) (fun i _ => hv i)
  refine eq.trans ?_
  congr 1
  ext c
  simp

theorem probability_fix (ν : Measure Ω) [IsProbabilityMeasure ν] (out : Ω → I → I)
    (meas : ∀ i, MeasurableSet {c | out c i = i})
    (hit : ∀ i, 2/3 ≤ ν.real {c | out c i = i}) :
    ∃ c, 2 * (Fintype.card I : ℝ) / 3 ≤ (#{i | out c i = i}:ℝ) := by
  let v := fun c => univ.filter (fun i => out c i = i)
  let U := Set.range v
  let f : Ω → ↥U := fun c => ⟨v c,c,rfl⟩
  let r := fun b : ↥U => Classical.choose b.property
  have eq (b : ↥U) : v (r b) = b.val := Classical.choose_spec b.property
  have hv (b : ↥U) : MeasurableSet {c | f c = b} := by
    have e : {c | f c = b} = ⋂ i, {c | (out c i = i ↔ i ∈ b.val)} := by
      ext c; simp [f,Subtype.ext_iff,Finset.ext_iff,v]
    rw [e]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ b.val
    · simpa [hi] using meas i
    · simp only [hi,iff_false]
      exact (meas i).compl
  let p := fun b : ↥U => ν.real {c | f c = b}
  have mp : ∑ b, p b = 1 := by
    simpa [p] using law_fibers ν f hv (fun _ => 0 = (0:ℕ))
  have ok (i : I) : 2/3 ≤ ∑ b, if out (r b) i = i then p b else 0 := by
    refine (hit i).trans (le_of_eq ?_)
    unfold p
    rw [law_fibers ν f hv (fun b => out (r b) i = i)]
    congr 1
    ext c
    have a := congrArg (fun s => i ∈ s) (eq (f c))
    simpa [f,v] using (Iff.of_eq a).symm
  obtain ⟨b,hb⟩ := coin_fix p (fun _ => measureReal_nonneg) mp (fun b => out (r b)) ok
  exact ⟨r b,hb⟩

abbrev Reply (X : Type) := List (Query X × ℝ) → Query X → ℝ

def interact (o : Reply X) : (q : ℕ) → Tree X I q → List (Query X × ℝ) → I
  | 0,t,_ => t
  | q+1,t,h => interact o q (t.2 (o h t.1)) ((t.1,o h t.1)::h)

omit [Fintype I] in
theorem fixed_reply (o : Query X → ℝ) (q : ℕ) (t : Tree X I q) (h : List (Query X × ℝ)) :
    interact (fun _ => o) q t h = play o q t := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih => exact ih _ _

variable [Fintype X]

def possibleQueries (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) (q : ℕ) :=
  ∃ (C : Type) (_ : MeasurableSpace C) (ν : Measure C) (_ : IsProbabilityMeasure ν)
    (t : C → Tree X I q), ∀ i (o : Reply X), (∀ h, legal μ (f i) τ (o h)) →
    MeasurableSet {c | interact o q (t c) [] = i} ∧ ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ν.real {c | interact o q (t c) [] = i}

def queryMinimum (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) :=
  if h : ∃ q, possibleQueries μ f τ q then Nat.find h else 0

omit [Fintype I] in
theorem certain_play (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) (i : I) (o : Reply X)
    (leg : ∀ h, legal μ (f i) τ (o h)) (q : ℕ) (t : Tree X I q)
    (ok : wins μ f τ q t i) (h : List (Query X × ℝ)) : interact o q t h = i := by
  induction q generalizing h with
  | zero => exact ok
  | succ q ih => exact ih _ (ok _ (leg h t.1)) _

theorem certain_possible (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ) (q : ℕ)
    (ok : solves μ f τ univ q) : possibleQueries μ f τ q := by
  obtain ⟨t,ht⟩ := ok
  refine ⟨Unit,⊤,Measure.dirac (),inferInstance,fun _ => t,?_⟩
  intro i o leg
  have e := certain_play μ f τ i o leg q t (ht i (mem_univ _)) []
  simp [e]
  norm_num

theorem all_lower (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (unit : ∀ i, corr μ (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0)
    (τ : ℝ) (ht : 0 < τ) (small : τ ≤ 1/2) (hn : 2 ≤ Fintype.card I)
    (q : ℕ) (ok : possibleQueries μ f τ q) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    1 ≤ q ∧ 2*N/3 ≤ 1 + q*A ∧
    Real.log 64 + Real.log A ≤ (3/2 : ℝ)^q *
      (Real.log 64 + Real.log A - Real.log (min A N / 2)) := by
  intro A N
  choose code hc he using fun ψ : Query X =>
    rounded_query univ (fun i => corr μ (contrast ψ) (f i)) τ ht
      (sq_energy μ pos mass f univ (fun i _ => unit i) (fun i _ j _ => orth i j)
        _ (contrast_bound ψ))
  let o := fun i ψ => center μ ψ + 2*τ*code ψ i
  have hl (i) : legal μ (f i) τ (o i) := by
    intro ψ
    unfold o
    rw [split_answer μ _ (sign i), add_sub_add_left_eq_sub]
    exact hc ψ i
  obtain ⟨C,ms,ν,prob,t,hit⟩ := ok
  have event (i) : MeasurableSet {c | play (o i) q (t c) = i} ∧
      2/3 ≤ ν.real {c | play (o i) q (t c) = i} := by
    simpa only [fixed_reply, Nat.cast_ofNat] using hit i (fun _ => o i) (fun _ => hl i)
  obtain ⟨c, good⟩ := probability_fix ν (fun c i => play (o i) q (t c))
    (fun i => (event i).1) (fun i => (event i).2)
  let s := univ.filter fun i => play (o i) q (t c) = i
  have sep (u : Finset I) (hs : u ⊆ s) : separated A q u :=
    fixed_separation μ τ code A he q (t c) u (fun i hi => (mem_filter.mp (hs hi)).2)
  have big := common_path A q s (sep s (Subset.refl _))
  change 2*N/3 ≤ (s.card : ℝ) at good
  have hN : 2 ≤ N := by unfold N; exact_mod_cast hn
  refine ⟨?_, good.trans big, ?_⟩
  · by_contra! hq
    rw [show q = 0 by omega, Nat.cast_zero] at big
    linarith
  have hA : 4 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let m := min ⌊A⌋₊ s.card
  obtain ⟨u, hu, eq⟩ := exists_subset_card_eq (show m ≤ s.card from min_le_right _ _)
  have lo : min A N / 2 ≤ (u.card : ℝ) := by
    rw [eq]
    unfold m
    rw [Nat.cast_min]
    exact le_min (by linarith [Nat.lt_floor_add_one A, min_le_left A N])
      (by linarith [min_le_right A N])
  have hi : (u.card : ℝ) ≤ A := by
    rw [eq]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hm : 0 < min A N / 2 := by
    have : 2 ≤ min A N := le_min (by linarith) hN
    linarith
  exact (depth_path A q u (sep u hu) (hm.trans_le lo) hi).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hm lo) _) (by positivity))

theorem minimum_queries (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I)
    (τ : ℝ) (ht : 0 < τ) (hh : τ < 1/((2:ℕ):ℝ)) :
    let A := 1/τ^2
    let N : ℝ := Fintype.card I
    let Q := queryMinimum μ f τ
    possibleQueries μ f τ Q ∧ (∀ q, possibleQueries μ f τ q → Q ≤ q) ∧
      sqScale A N ≤ ((8:ℕ):ℝ)*Q ∧ Q ≤ queryBudget A N ∧
      solves μ f τ univ (queryBudget A N) ∧ (queryBudget A N : ℝ) ≤ ((2:ℕ):ℝ)^43 * sqScale A N := by
  intro A N Q
  simp only [Nat.cast_ofNat] at hh ⊢
  obtain ⟨_,upper,estimate⟩ := adaptive_queries μ pos mass f sign orth hn τ ht hh
  have ok := certain_possible _ _ _ _ upper
  have ex : ∃ q, possibleQueries μ f τ q := ⟨_,ok⟩
  have eq : Q = Nat.find ex := by unfold Q queryMinimum; rw [dite_eq_left ex]
  have usable : possibleQueries μ f τ Q := eq.symm ▸ Nat.find_spec ex
  have best (q) (e : possibleQueries μ f τ q) : Q ≤ q := eq.le.trans (Nat.find_min' ex e)
  refine ⟨usable,best,?_,best _ ok,upper,estimate⟩
  have unit (i) : corr μ (f i) (f i) = 1 := by
    unfold corr
    simp_rw [mul_assoc,← sq,← sq_abs (f i _),sign,one_pow,mul_one]
    exact mass
  obtain ⟨depth,common,deep⟩ := all_lower μ pos mass f sign unit orth τ ht hh.le hn Q usable
  have ha : 1 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact scale_lower A N ha (by unfold N; exact_mod_cast hn) Q depth common deep

omit [Fintype I] in
theorem two_target_obstruction (μ : X → ℝ) (f : I → X → ℝ) (τ : ℝ)
    (q : ℕ) (i j : I) (ne : i ≠ j) (a b : Query X → ℝ)
    (ha : legal μ (f i) τ a) (hb : legal μ (f j) τ b) (eq : q = 0 ∨ a = b) :
    ¬ possibleQueries μ f τ q := by
  rintro ⟨C,ms,ν,prob,t,hit⟩
  let E := {c | interact (fun _ => a) q (t c) [] = i}
  let F := {c | interact (fun _ => b) q (t c) [] = j}
  have dis : Disjoint E F := by
    apply Set.disjoint_left.mpr
    intro c hc he
    have same : interact (fun _ => a) q (t c) [] = interact (fun _ => b) q (t c) [] := by
      rcases eq with rfl|rfl <;> rfl
    exact ne ((Eq.symm hc).trans (same.trans he))
  have p : (2:ℝ)/3 ≤ ν.real E := (hit i _ (fun _ => ha)).2
  have u : (2:ℝ)/3 ≤ ν.real F := (hit j _ (fun _ => hb)).2
  have z := measureReal_union (μ := ν) dis (hit j _ (fun _ => hb)).1
  have m : ν.real (E ∪ F) ≤ 1 := by simp
  linarith

theorem query_endpoints (μ : X → ℝ) (pos : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (f : I → X → ℝ) (sign : ∀ i x, |f i x| = 1)
    (orth : ∀ i j, i ≠ j → corr μ (f i) (f j) = 0) (hn : 2 ≤ Fintype.card I) :
    queryMinimum μ f 0 = 1 ∧ solves μ f 0 univ 1 ∧
    (∀ τ : ℝ, 1/((2:ℕ):ℝ) ≤ τ → ∀ q, ¬ possibleQueries μ f τ q) := by
  simp only [Nat.cast_ofNat]
  obtain ⟨i,_,j,_,ne⟩ := one_lt_card.mp (show 1 < (univ : Finset I).card by rw [card_univ]; omega)
  have unit (u) : corr μ (f u) (f u) = 1 := by
    unfold corr
    simp_rw [mul_assoc,← sq,← sq_abs (f u _),sign,one_pow,mul_one]
    exact mass
  let : Nonempty I := ⟨i⟩
  have sol := exact_query μ f sign unit orth
  refine ⟨?_,sol,?_⟩
  · have e := certain_possible _ _ _ _ sol
    have ex : ∃ q, possibleQueries μ f 0 q := ⟨1,e⟩
    unfold queryMinimum
    rw [dite_eq_left ex]
    have lo : ¬ possibleQueries μ f 0 0 :=
      two_target_obstruction μ f 0 0 i j ne (exactAnswer μ (f i)) (exactAnswer μ (f j))
        (fun _ => by simp) (fun _ => by simp) (.inl rfl)
    have nz : Nat.find ex ≠ 0 := fun z => lo (z ▸ Nat.find_spec ex)
    have le := Nat.find_min' ex e
    omega
  · intro τ ht q
    let o := fun ψ => (exactAnswer μ (f i) ψ + exactAnswer μ (f j) ψ)/2
    have l (ψ) := abs_le.mp (answer_distance μ pos mass _ _ (sign i) (sign j) (orth i j ne) ψ)
    exact two_target_obstruction μ f τ q i j ne o o
      (fun ψ => by unfold o; exact abs_le.mpr ⟨by linarith [l ψ],by linarith [l ψ]⟩)
      (fun ψ => by unfold o; exact abs_le.mpr ⟨by linarith [l ψ],by linarith [l ψ]⟩) (.inr rfl)

/-- Expectation of a statistic of a finite-valued random program. -/
def programMean (ν : Measure Ω) (v : Ω → I) (g : I → ℝ) :=
  ∑ i, ν.real {c | v c = i} * g i

theorem law_normalized (ν : Measure Ω) [IsProbabilityMeasure ν] (v : Ω → I)
    (hv : ∀ i, MeasurableSet {c | v c = i}) :
    ∑ i, ν.real {c | v c = i} = 1 := by
  simpa using law_fibers ν v hv (fun _ => 0 = (0:ℕ))

variable {W : Type} [Fintype W] {n k a r M T : ℕ}

abbrev programFinite : Fintype (Program n k a r W) :=
  let _ : Fintype (W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin r → W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin a → Fin r → W → Cube n → Bool → W) := inferInstance
  let _ : Fintype (Fin a → W → W) := inferInstance
  let _ : Fintype (W → Support n k) := inferInstance
  inferInstanceAs (Fintype (W × (Fin a → Fin r → W → Cube n → Bool → W) × (Fin a → W → W) × (W → Support n k)))

attribute [local instance] programFinite

theorem random_program (ν : Measure Ω) [IsProbabilityMeasure ν]
    (v : Ω → Program n k a r W) (hv : ∀ i, MeasurableSet {c | v c = i})
    (width : Fintype.card W ≤ 2^M) (each : Bool)
    (ok : if each then ∀ s, 2/3 ≤ programMean ν v (fun P => identify P s)
          else 2/3 ≤ programMean ν v average) :
    feasible n k M (a*r) each :=
  ⟨a,r,W,Program n k a r W,inferInstance,inferInstance,
    fun i => ν.real {c | v c = i},id,rfl,width,fun _ => measureReal_nonneg,
    law_normalized ν v hv,ok⟩

abbrev PolyProgram (n d T : ℕ) (W : Type) :=
  W × (Fin T → W → PolyRow n → W) × (W → Coeff n d)

def finiteSuccess {d : ℕ} (P : PolyProgram n d T W) :=
  polySuccess (fun j => if h : j < T then P.2.1 ⟨j,h⟩ else fun w _ => w) P.1 T P.2.2

open Filter in
theorem random_polynomial_tradeoff (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] (M T : ℕ), Fintype.card W ≤ 2^M →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (v : Ω → PolyProgram n (d+1) T W), (∀ i, MeasurableSet {c | v c = i}) →
      ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ programMean ν v finiteSuccess →
      dimPoly n (d+1) ≤ T ∧
      (n*dimPoly n (d+1) < memoryConstant d * M ∨ ((2:ℕ):ℝ)^((n:ℝ)/((65536:ℕ):ℝ)) < T) := by
  simp only [Nat.cast_ofNat]
  filter_upwards [polynomial_tradeoff d] with n bound
  intro W fw M T width Ω ms ν hp v hv ok
  have total := law_normalized ν v hv
  have ne : (univ : Finset (PolyProgram n (d+1) T W)).Nonempty := by
    by_contra z
    rw [not_nonempty_iff_eq_empty.mp z,sum_empty] at total
    norm_num at total
  obtain ⟨P,_,best⟩ := univ.exists_max_image finiteSuccess ne
  have good : 2/3 ≤ finiteSuccess P := by
    refine ok.trans ?_
    unfold programMean
    simpa only [← sum_mul,total,one_mul] using sum_le_sum (s := univ) fun i hi =>
      mul_le_mul_of_nonneg_left (best i hi) (measureReal_nonneg (μ := ν) (s := {c | v c = i}))
  unfold finiteSuccess at good
  exact ⟨poly_counting _ _ _ _ good,bound _ _ _ _ _ _ width good⟩


open Real in
theorem randomized_one_row (ν : Measure Ω) [IsProbabilityMeasure ν]
    (v : Ω → Program n k a r W) (hv : ∀ i, MeasurableSet {c | v c = i})
    (width : Fintype.card W ≤ 2^M) (kn : k ≤ n) (b : ℕ) (hb : 0 < b) :
    programMean ν v average ≤ 1/(n.choose k:ℝ) +
      √(((2:ℕ):ℝ)*(a*r:ℕ)*((2*b-1)^k * ((2:ℕ):ℝ)^((M:ℝ)/b)) / n.choose k) := by
  simp only [Nat.cast_ofNat]
  let C := 1/(n.choose k:ℝ) + √(2*(a*r:ℕ)*((2*b-1)^k * (2:ℝ)^((M:ℝ)/b)) / n.choose k)
  have point (P : Program n k a r W) : average P ≤ C := by
    obtain ⟨d,u,out,eq⟩ := compile_program P
    unfold average
    simp_rw [eq]
    refine (one_row d u _ out kn b hb).trans (add_le_add_right (sqrt_le_sqrt ?_) _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]) _)
    refine le_trans (rpow_le_rpow (by positivity)
      (show (Fintype.card W:ℝ) ≤ (2:ℝ)^M by exact_mod_cast width) (by positivity)) ?_
    rw [← rpow_natCast,← rpow_mul (by norm_num : (0:ℝ) ≤ 2),← mul_div_assoc,mul_one]
  unfold programMean
  simpa only [← sum_mul,law_normalized ν v hv,one_mul] using
    sum_le_sum (s := univ) fun P _ => mul_le_mul_of_nonneg_left (point P)
      (measureReal_nonneg (μ := ν) (s := {c | v c = P}))

end SparseParity

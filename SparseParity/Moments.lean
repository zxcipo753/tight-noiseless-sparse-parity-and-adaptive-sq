module
public import SparseParity.Binary
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k : ℕ}

def outside (l : List (Support n k)) :=
  univ.filter fun s : Support n k => s.val ∉ binarySpan l

def residualMass (y : Bool) (f : Support n k → ℝ) (x : Cube n) (l : List (Support n k)) :=
  ∑ s ∈ outside l, f s * rowRatio y s x

theorem minimize_span (p : ℕ) (hp : 0 < p) (y : Bool) (f : Support n k → ℝ) (x : Cube n) :
    ∃ l : List (Support n k), l.length < p ∧
      ∀ t : List (Support n k), t.length < p → residualMass y f x l ≤ residualMass y f x t := by
  classical
  let fam := univ.filter fun U : Finset (Support n k) =>
    ∃ l : List (Support n k), l.length < p ∧ outside l = U
  have mem (l : List (Support n k)) (h : l.length < p) : outside l ∈ fam :=
    mem_filter.mpr ⟨mem_univ _,l,h,rfl⟩
  obtain ⟨U,hU,best⟩ := fam.exists_min_image (fun U => ∑ s ∈ U, f s * rowRatio y s x)
    ⟨_,mem [] hp⟩
  obtain ⟨l,hl,rfl⟩ := (mem_filter.mp hU).2
  exact ⟨l,hl,fun t ht => best _ (mem t ht)⟩

/-- Equation (7) integrated over the actual cube, for either reference label.
The minimizing span can depend on the entire fresh row. -/
theorem sparse_moment (p : ℕ) (hp : 0 < p) (y : Bool) (f : Support n k → ℝ)
    (hf : ∀ s, 0 ≤ f s) :
    ∃ L : Cube n → List (Support n k), (∀ x, (L x).length < p) ∧
      (∀ x t, List.length t < p → residualMass y f x (L x) ≤ residualMass y f x t) ∧
      ∑ x, residualMass y f x (L x) ^ p ≤ (2:ℝ)^n * (∑ s, f s)^p := by
  choose L valid best using minimize_span p hp y f
  refine ⟨L,valid,best,?_⟩
  have pos (s : Support n k) (x : Cube n) : 0 ≤ rowRatio y s x := by
    rw [ratio_exact]; split <;> norm_num
  have h := deletion_moment univ (fun _ => 1) (fun _ => zero_le_one) f (rowRatio y) pos
    outside (∑ s, f s) (2^n) (sum_nonneg fun i _ => hf i) (by positivity) hf
    (fun l => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i))
    independentMasks (by simp [independentMasks,binarySpan])
    (fun l hl i hi => ⟨(mem_filter.mp hi).2,hl⟩)
    p (fun t ht _ => by simpa using (tuple_exact y t ht).le)
    (fun x => residualMass y f x (L x))
    (fun x => sum_nonneg fun s _ => mul_nonneg (hf s) (pos s x)) best
  simpa using h

theorem low_pivot_count (l : List (Support n k)) :
    ∃ I : Mask n, I.card ≤ l.length ∧ ∀ h : ℕ,
      #{s : Support n k | s.val ∈ binarySpan l ∧ (s.val ∩ I).card < h} ≤
        ∑ d ∈ range h, l.length.choose d := by
  obtain ⟨I,hI,inj⟩ := pivot_projection l
  refine ⟨I,hI,fun h => ?_⟩
  let v := univ.filter fun s : Support n k => s.val ∈ binarySpan l
  have e := pivot_count v (fun s => s.val ∩ I) I h (fun _ _ => inter_subset_right)
    (fun _ hs _ ht eq => Subtype.ext (inj (mem_filter.mp hs).2 (mem_filter.mp ht).2 eq))
  unfold v at e
  rw [filter_filter] at e
  exact e.trans (sum_le_sum fun _ _ => Nat.choose_le_choose _ hI)

end SparseParity

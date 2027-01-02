module
public import SparseParity.Program
public import SparseParity.Interval
@[expose] public section
noncomputable section
open Finset
open scoped symmDiff
namespace SparseParity
variable {n k : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)

/-- Binary linear span, using symmetric difference for vector addition. -/
def binarySpan : List (Support n k) → Finset (Mask n)
  | [] => {∅}
  | s::l => binarySpan l ∪ (binarySpan l).image (fun t => s.val ∆ t)

theorem span_step (s : Support n k) (l : List (Support n k)) (t : Mask n) :
    t ∈ binarySpan (s::l) ↔ t ∈ binarySpan l ∨ s.val ∆ t ∈ binarySpan l := by
  rw [binarySpan,mem_union,mem_image]
  constructor
  · rintro (h|⟨x,h,rfl⟩)
    · exact Or.inl h
    · right; rwa [symmDiff_symmDiff_cancel_left]
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨_,h,symmDiff_symmDiff_cancel_left _ _⟩

theorem span_add (l : List (Support n k)) (x y : Mask n)
    (hx : x ∈ binarySpan l) (hy : y ∈ binarySpan l) : x ∆ y ∈ binarySpan l := by
  induction l generalizing x y with
  | nil => simp [binarySpan] at hx hy; simp [binarySpan,hx,hy]
  | cons s l ih =>
    rw [span_step] at hx hy ⊢
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact .inl (ih _ _ hx hy)
    · right; rw [symmDiff_comm x y, ← symmDiff_assoc]; exact ih _ _ hy hx
    · right; rw [← symmDiff_assoc]; exact ih _ _ hx hy
    · left
      have e := ih _ _ hx hy
      rwa [symmDiff_comm s.val x, symmDiff_assoc, symmDiff_symmDiff_cancel_left] at e

theorem span_pivots (l : List (Support n k)) :
    ∃ I : Mask n, I.card ≤ l.length ∧
      ∀ x ∈ binarySpan l, Disjoint x I → x = ∅ := by
  induction l with
  | nil => exact ⟨∅,le_rfl,fun x h _ => mem_singleton.mp h⟩
  | cons s l ih =>
    obtain ⟨I, size, ker⟩ := ih
    by_cases ok : ∀ x ∈ binarySpan (s::l), Disjoint x I → x = ∅
    · exact ⟨I,by simp; omega,ok⟩
    push Not at ok
    obtain ⟨x,hx,dx,ne⟩ := ok
    obtain ⟨j,hj⟩ := ne
    have old := (span_step _ _ _ |>.mp hx).resolve_left (fun h => ((show x ≠ ∅ from nonempty_iff_ne_empty.mp ⟨j,hj⟩) (ker x h dx)))
    refine ⟨insert j I, (card_insert_le _ _).trans (Nat.succ_le_succ size),?_⟩
    intro y hy dy
    have d := Disjoint.mono_right (subset_insert j I) dy
    rcases (span_step _ _ _).mp hy with h|h
    · exact ker y h d
    have e := span_add l _ _ old h
    rw [symmDiff_comm s.val x, symmDiff_assoc, symmDiff_symmDiff_cancel_left] at e
    have h0 := ker _ e (by
      apply disjoint_left.mpr
      intro i hi hi'
      rcases mem_symmDiff.mp hi with a|a
      · exact disjoint_left.mp dx a.1 hi'
      · exact disjoint_left.mp d a.1 hi')
    have h1 : j ∈ x ∆ y := mem_symmDiff.mpr (.inl ⟨hj,fun a =>
      disjoint_left.mp dy a (mem_insert_self _ _)⟩)
    simp [h0] at h1

theorem pivot_projection (l : List (Support n k)) :
    ∃ I : Mask n, I.card ≤ l.length ∧ Set.InjOn (fun x => x ∩ I) ↑(binarySpan l) := by
  obtain ⟨I,hI,ker⟩ := span_pivots l
  refine ⟨I,hI,?_⟩
  intro x hx y hy he
  have h := ker _ (span_add l x y hx hy) (by
    apply disjoint_left.mpr
    intro i hi hi'
    have e : i ∈ x ∩ I ↔ i ∈ y ∩ I := by change x ∩ I = y ∩ I at he; rw [he]
    simp only [mem_inter,hi',and_true] at e
    rcases mem_symmDiff.mp hi with h|h
    · exact h.2 (e.mp h.1)
    · exact h.2 (e.mpr h.1))
  ext i
  by_contra hne
  have hh : i ∈ x ∆ y := by rw [mem_symmDiff]; tauto
  simp [h] at hh

theorem walsh_add (s t : Mask n) (x : Cube n) :
    walsh (s ∆ t) x = walsh s x * walsh t x := by
  have e : s ∆ t = (s ∪ t) \ (s ∩ t) := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have a : walsh (s ∆ t) x * walsh (s ∩ t) x = walsh (s ∪ t) x := by
    rw [e]
    exact prod_sdiff (inter_subset_left.trans subset_union_left)
  have b : walsh (s ∪ t) x * walsh (s ∩ t) x = walsh s x * walsh t x := prod_union_inter
  rw [← b,← a,mul_assoc,← sq,walsh_sign,mul_one]

def independentMasks : List (Support n k) → Prop
  | [] => (binarySpan ([] : List (Support n k))).card = 1
  | s::l => s.val ∉ binarySpan l ∧ independentMasks l

def rowRatio (y : Bool) (s : Support n k) (x : Cube n) : ℝ :=
  1 + (if y then -1 else 1) * walsh s.val x

theorem ratio_exact (y : Bool) (s : Support n k) (x : Cube n) :
    rowRatio y s x = if parity s x = y then 2 else 0 := by
  rw [rowRatio,parity_sign]
  cases y <;> cases parity s x <;> norm_num

theorem off_span (y : Bool) (l : List (Support n k)) (t : Mask n) (h : t ∉ binarySpan l) :
    ∑ x, walsh t x * density (rowRatio y) l x = 0 := by
  induction l generalizing t with
  | nil =>
    have ne : t ≠ ∅ := by simpa [binarySpan] using h
    simpa [density,show ∀ x : Cube n, walsh ∅ x = 1 from fun _ => by simp [walsh]]
      using walsh_orthogonal t ∅ ne
  | cons s l ih =>
    rw [span_step,not_or] at h
    have eq (x : Cube n) :
        walsh t x * density (rowRatio y) (s::l) x =
        walsh t x * density (rowRatio y) l x +
          (if y then -1 else 1) * (walsh (s.val ∆ t) x * density (rowRatio y) l x) := by
      rw [walsh_add]
      simp only [density,List.map_cons,List.prod_cons,rowRatio]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,ih _ h.1,ih _ h.2,mul_zero,add_zero]

theorem tuple_exact (y : Bool) (l : List (Support n k)) (h : independentMasks l) :
    ∑ x, density (rowRatio y) l x = (2:ℝ)^n := by
  induction l with
  | nil => simp [density,Cube]
  | cons s l ih =>
    have eq (x : Cube n) : density (rowRatio y) (s::l) x =
        density (rowRatio y) l x + (if y then -1 else 1) *
          (walsh s.val x * density (rowRatio y) l x) := by
      simp only [density,List.map_cons,List.prod_cons,rowRatio]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,off_span y l _ h.1,ih h.2,mul_zero,add_zero]

end SparseParity

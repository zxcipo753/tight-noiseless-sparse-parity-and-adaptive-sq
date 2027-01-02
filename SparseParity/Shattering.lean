module
public import SparseParity.Polynomial
@[expose] public section
noncomputable section
open Finset Real
open scoped symmDiff Classical
namespace SparseParity
variable {n : ℕ}

def dependentInputs (d : ℕ) (A : Mask n) (S : Finset (Mask n)) :=
  A.powerset.filter fun x => ∀ f : Coeff n d,
    (∀ s ∈ f, s.val ⊆ A) → (∀ u ∈ S, signEval f u = 1) → signEval f x = 1

def homogeneous (d : ℕ) (B : Mask n) :=
  univ.filter fun m : Monomial n d => m.val ⊆ B ∧ m.val.card = d

theorem homogeneous_count (d : ℕ) (B : Mask n) : (homogeneous d B).card = B.card.choose d := by
  rw [← card_powersetCard]
  apply card_bij (fun m _ => m.val)
  · exact fun _ hm => mem_powersetCard.mpr (mem_filter.mp hm).2
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro t ht
    obtain ⟨h,e⟩ := mem_powersetCard.mp ht
    exact ⟨⟨t,e.le⟩,mem_filter.mpr ⟨mem_univ _,h,e⟩,rfl⟩

theorem shatter_rank (d : ℕ) (A : Mask n) (S : Finset (Mask n)) (B : Mask n)
    (sh : (dependentInputs d A S).Shatters B) : B.card.choose d ≤ S.card := by
  obtain ⟨t,ht,sub⟩ := sh.exists_superset
  have ba := sub.trans (mem_powerset.mp (mem_filter.mp ht).1)
  let U := homogeneous d B
  let trace := fun (f : Coeff n d) (u : ↥S) => decide (signEval f u.val = 1)
  have inj : Set.InjOn trace ↑U.powerset := by
    intro f hf g hg eq
    have sub' : f ∆ g ⊆ U := by
      intro s hs
      rcases mem_symmDiff.mp hs with a|a
      · exact mem_powerset.mp hf a.1
      · exact mem_powerset.mp hg a.1
    have one (u) (hu : u ∈ S) : signEval (f ∆ g) u = 1 := by
      have e := congrFun eq ⟨u,hu⟩
      simp [trace] at e
      rw [eval_add]
      have a := sign_square f u
      have b := sign_square g u
      by_cases c : signEval f u = 1
      · rw [c,e.mp c,one_mul]
      · have z := mt e.mpr c
        have m (x : ℝ) (hx : x^2 = 1) (ne : x ≠ 1) : x = -1 := by
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
            (show (x-1)*(x+1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr ne))
        rw [m _ a c,m _ b z]; norm_num
    have empty : f ∆ g = ∅ := by
      by_contra ne
      obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨sb,sd⟩ := (mem_filter.mp (sub' hs)).2
      obtain ⟨x,hx,bx⟩ := sh sb
      have ok := (mem_filter.mp hx).2 (f ∆ g) (fun m hm =>
        (mem_filter.mp (sub' hm)).2.1.trans ba) one
      have eval : signEval (f ∆ g) x = -1 := by
        unfold signEval
        rw [prod_eq_single s]
        · rw [ite_eq_left (show s.val ⊆ x by rw [← bx]; exact inter_subset_right)]
        · intro m hm ne'
          obtain ⟨mb,md⟩ := (mem_filter.mp (sub' hm)).2
          rw [ite_eq_right (show ¬ m.val ⊆ x from fun mx => ne' (Subtype.ext
            (eq_of_subset_of_card_le (by rw [← bx]; exact subset_inter mb mx)
              (md.trans sd.symm).ge)))]
        · exact fun a => (a hs).elim
      linarith
    ext i
    have a : i ∉ (f ∆ g) := by simp [empty]
    rw [mem_symmDiff] at a
    tauto
  have bound := card_le_card_of_injOn (s := U.powerset) (t := univ) trace
    (fun _ _ => mem_univ _) inj
  simp only [card_powerset,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at bound
  rw [← homogeneous_count]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem dependent_count (d h : ℕ) (A : Mask n) (S : Finset (Mask n))
    (rank : S.card < h.choose d) :
    (dependentInputs d A S).card ≤ ∑ i ∈ range h, n.choose i := by
  refine (card_le_card_shatterer _).trans ?_
  let U := (range h).biUnion fun i => (univ : Mask n).powersetCard i
  have sub : (dependentInputs d A S).shatterer ⊆ U := by
    intro B hb
    have b := shatter_rank d A S B (mem_shatterer.mp hb)
    have lt : B.card < h := lt_of_not_ge fun e => rank.not_ge ((Nat.choose_le_choose d e).trans b)
    exact mem_biUnion.mpr ⟨B.card,mem_range.mpr lt,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simp))

theorem small_shadow (n : ℕ) (h : ℕ) (hp : 0 < h) (hl : 128*h ≤ n) (hu : n ≤ 256*h) :
    ∑ i ∈ range h, n.choose i ≤ 2^(11*h) := by
  have c : n.choose h ≤ (2^10)^h := by
    have e := (choose_upper n h hp (by omega)).trans (pow_le_pow_left₀ (by positivity)
      (show (3*n/h:ℝ) ≤ 2^10 by
        rw [div_le_iff₀ (by positivity)]; exact_mod_cast (show 3*n ≤ 2^10*h by omega)) h)
    exact_mod_cast e
  refine le_trans (sum_le_sum (fun i hi => (choose_increasing
    (mem_range.mp hi).le (show h ≤ n/2 by omega)).trans c)) ?_
  rw [sum_const,card_range,smul_eq_mul,← pow_mul]
  have e : h ≤ 2^h := (Nat.lt_two_pow_self).le
  exact (Nat.mul_le_mul_right _ e).trans_eq (by rw [← pow_add]; congr 1; omega)

end SparseParity

module
public import SparseParity.Buffer
@[expose] public section
noncomputable section
open Finset
namespace SparseParity
variable {n k b a r : ℕ}

def falseMatch (i : Fin a) (s t : Support n k) (r : ℕ) : Finset (Sample n a r) :=
  if s = t then ∅ else
    univ.filter fun x => ∀ j, walsh t.val (x i j) = walsh s.val (x i j)

theorem false_rate (i : Fin a) (s t : Support n k) (r : ℕ) :
    (falseMatch i s t r).card * 2^r ≤ Fintype.card (Sample n a r) := by
  unfold falseMatch
  split
  · simp
  · rename_i ne
    have h := one_coordinate a i
      (univ.filter fun x : Fin r → Cube n => ∀ j, walsh t.val (x j) = walsh s.val (x j))
      (2^r) (by simpa [Cube] using collision t.val s.val (fun h => ne (Subtype.ext h.symm)) r)
    simpa [Sample,Cube] using h.le

def falseUnion (T : Fin a → Finset (Support n k)) (s : Support n k) (r : ℕ) :=
  univ.biUnion fun i => (T i).biUnion fun t => falseMatch i s t r

theorem false_bound (T : Fin a → Finset (Support n k)) (s : Support n k) (r : ℕ) :
    (falseUnion T s r).card * 2^r ≤ (∑ i, (T i).card) * Fintype.card (Sample n a r) := by
  unfold falseUnion
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro i _
  exact block_error (T i) (fun t => falseMatch i s t r) _ r (Subset.refl _)
    (fun t _ => false_rate i s t r)

theorem buffered_success (B : Fin a → Support n b) (fallback s : Support n k) (r : ℕ)
    (hit : ∃ i, s.val ⊆ (B i).val) :
    1 - (a * b.choose k : ℕ) / (2:ℝ)^r ≤ identify (learner B fallback r) s := by
  apply failure_to_success
  let T := fun i => inside (B i) k
  have h := false_bound T s r
  have size : (∑ i, (T i).card) = a*b.choose k := by simp [T,inside_card]
  rw [size] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  have ne := (mem_filter.mp hx).2
  obtain ⟨j,hj⟩ := hit
  have hs : s ∈ T j := mem_filter.mpr ⟨mem_univ _,hj⟩
  obtain ⟨i,hi,eq⟩ := accepted B fallback x (labels s x)
    ⟨j,s,hs,fun l => local_parity _ _ hs _⟩
  let t := predict (learner B fallback r) x s
  refine mem_biUnion.mpr ⟨i,mem_univ _, mem_biUnion.mpr ⟨t,hi,?_⟩⟩
  rw [falseMatch,ite_eq_right (Ne.symm ne)]
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun l => ?_⟩
  have he : parity t (x i l) = parity s (x i l) :=
    (local_parity (B i) t hi _).symm.trans (eq l)
  rw [parity_sign,parity_sign,he]

theorem through_count (s : Support n k) (b : ℕ) (hk : k ≤ b) :
    #{B : Support n b | s.val ⊆ B.val} = (n-k).choose (b-k) := by
  have hc : (univ \ s.val).card = n-k := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,weight]
  conv_rhs => rw [← hc,← card_powersetCard]
  apply card_bij (fun B _ => B.val \ s.val)
  · intro B h
    have sub := (mem_filter.mp h).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset sub,weight,weight]⟩
  · intro B h D g eq
    apply Subtype.ext
    have p := (mem_filter.mp h).2
    have q := (mem_filter.mp g).2
    rw [← sdiff_union_of_subset p, eq, sdiff_union_of_subset q]
  · intro t ht
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
    have dis : Disjoint t s.val := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2
    have c : (t ∪ s.val).card = b := by rw [card_union_of_disjoint dis,size,weight]; omega
    refine ⟨⟨t ∪ s.val,mem_powersetCard.mpr ⟨subset_univ _,c⟩⟩,
      mem_filter.mpr ⟨mem_univ _,subset_union_right⟩,?_⟩
    change (t ∪ s.val) \ s.val = t
    ext i
    by_cases h : i ∈ t
    · simp [h,disjoint_left.mp dis h]
    · simp [h]

theorem finite_cover (n k b a : ℕ) (hk : k ≤ b)
    (budget : n.choose k * (n.choose b - (n-k).choose (b-k))^a < (n.choose b)^a) :
    ∃ B : Fin a → Support n b, ∀ s : Support n k, ∃ i, s.val ⊆ (B i).val := by
  have miss (s : Support n k) :
      #{B : Support n b | ¬ s.val ⊆ B.val} ≤ n.choose b - (n-k).choose (b-k) := by
    have e := card_filter_add_card_filter_not (s := univ) (fun B : Support n b => s.val ⊆ B.val)
    rw [through_count s b hk,card_univ,support_card] at e
    omega
  obtain ⟨B,h⟩ := cover univ (fun (s : Support n k) (B : Support n b) => s.val ⊆ B.val)
    _ a (fun s _ => miss s) (by rw [card_univ,support_card,support_card]; exact budget)
  exact ⟨B,fun s => h s (mem_univ _)⟩

theorem cover_program (n k b a r M : ℕ) (hk : k ≤ b) (hn : b ≤ n)
    (budget : n.choose k * (n.choose b - (n-k).choose (b-k))^a < (n.choose b)^a)
    (space : n.choose k + 2^(r*(b+1)) ≤ 2^M) (accuracy : 3*a*b.choose k ≤ 2^r) :
    Fintype.card (Store n k b r) ≤ 2^M ∧
    ∃ P : Program n k a r (Store n k b r), ∀ s, 2/3 ≤ identify P s := by
  obtain ⟨B,h⟩ := finite_cover n k b a hk budget
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Support n k) by
    rw [support_card]; exact Nat.choose_pos (hk.trans hn))
  refine ⟨by rwa [store_size], learner B s r,fun t =>
    le_trans ?_ (buffered_success B s t r (h t))⟩
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  push_cast
  linarith [show (3:ℝ)*a*b.choose k ≤ 2^r by exact_mod_cast accuracy]

end SparseParity

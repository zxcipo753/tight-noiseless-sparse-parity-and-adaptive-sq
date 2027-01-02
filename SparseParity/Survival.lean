module
public import SparseParity.Merging
public import SparseParity.Observation
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R S A : Type}

def pairView (i t : ℕ) (l : History W R) := ((l (min i t)).1,(l t).1)

def pairEdge (d : StreamEdge W R) (i t : ℕ) (y : W × W) (x : R) :=
  let w := d t y.2 x
  (if i ≤ t then y.1 else w,w)

theorem pair_next (d : StreamEdge W R) (i t : ℕ) (l : History W R) (x : R) :
    pairView i (t+1) (advance d t l x) = pairEdge d i t (pairView i t l) x := by
  unfold pairView pairEdge
  by_cases e : i ≤ t
  · simp [e,min_eq_left (show i ≤ t+1 by omega),advance,show i ≠ t+1 by omega]
  · simp [e,min_eq_right (show t+1 ≤ i by omega),advance]

abbrev Policy (W R A : Type) := ℕ → W × W → R → A

def kept (erase : A → S → Prop) (i : ℕ) (L : Policy W R A) (s : S)
    (t : ℕ) (l : History W R) :=
  ∀ j < t, ¬ erase (L j (pairView i j l) (l (j+1)).2) s

theorem kept_step (d : StreamEdge W R) (erase : A → S → Prop) (i : ℕ)
    (L : Policy W R A) (s : S) (t : ℕ) (l : History W R) (x : R)
    (a : W × W → R → A) :
    kept erase i (Function.update L t a) s (t+1) (advance d t l x) ↔
      kept erase i L s t l ∧ ¬ erase (a (pairView i t l) x) s := by
  have e (j : ℕ) (hj : j ≤ t) : advance d t l x j = l j := by
    simp [advance,show j ≠ t+1 by omega]
  have pair (j : ℕ) (hj : j ≤ t) : pairView i j (advance d t l x) = pairView i j l := by
    unfold pairView; rw [e j hj,e _ ((min_le_right i j).trans hj)]
  have last : advance d t l x (t+1) = (d t (l t).1 x,x) := by simp [advance]
  unfold kept
  rw [Nat.forall_lt_succ_right]
  simp only [pair t le_rfl,Function.update_self,last]
  apply and_congr_left
  intro _
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [pair j (by omega),e _ (by omega),Function.update_of_ne (by omega : j ≠ t)]

variable [Fintype R] [Fintype S]

/-- Integrated one-row hypothesis, obtained by minimizing the residual
in (7). Actions are chosen before summing over concepts. -/
def rowMoment (q : R → ℝ) (D : S → R → ℝ) (erase : A → S → Prop) (p : ℕ) (G : ℝ) :=
  ∀ f : S → ℝ, (∀ s, 0 ≤ f s) → ∃ a : R → A,
    ∑ x, q x * (∑ s, if erase (a x) s then 0 else f s * D s x)^p ≤ G * (∑ s, f s)^p

variable [Fintype W]
theorem auxiliary [Nonempty A] (d : StreamEdge W R) (q : R → ℝ) (D : S → R → ℝ)
    (erase : A → S → Prop) (p : ℕ) (G : ℝ) (hq : ∀ x, 0 ≤ q x)
    (hd : ∀ s x, 0 ≤ D s x) (hg : 0 ≤ G) (moment : rowMoment q D erase p G)
    (h : History W R) (i t : ℕ) (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) (tot : ∑ s, c s ≤ 1) :
    ∃ (L : Policy W R A) (u : W × W → S → ℝ), (∀ y s, 0 ≤ u y s) ∧
      (∀ (s : S) (g : W × W → ℝ),
        pathEval d (fun x => q x * D s x) 0 t h
          (fun l => if kept erase i L s t l then c s * g (pairView i t l) else 0) =
        pathEval d q 0 t h (fun l => u (pairView i t l) s * g (pairView i t l))) ∧
      pathEval d q 0 t h (fun l => (∑ s, u (pairView i t l) s)^p) ≤ G^t := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => Classical.arbitrary A,fun _ => c,fun _ => hc,?_,?_⟩
    · intro s g; simp [pathEval,kept]
    · simpa [pathEval] using pow_le_pow_left₀ (sum_nonneg fun s _ => hc s) tot p
  | succ t ih =>
    obtain ⟨L,u,hu,law,cost⟩ := ih
    choose a ha using fun y => moment (u y) (hu y)
    let b := fun y x s => if erase (a y x) s then 0 else u y s * D s x
    have hb (y x s) : 0 ≤ b y x s := by
      unfold b; split; exact le_rfl; exact mul_nonneg (hu _ _) (hd _ _)
    obtain ⟨v,hv,update,bound⟩ := path_merge d q hq h t (pairView i t) b hb p (pairEdge d i t)
    refine ⟨Function.update L t a,v,hv,?_,?_⟩
    · intro s g
      simp only [pathEval,ite_eq_left (Nat.zero_le t),kept_step,pair_next]
      rw [update]
      let F := fun y => ∑ x, q x *
        (if erase (a y x) s then 0 else D s x * g (pairEdge d i t y x))
      refine Eq.trans ?_ ((law s F).trans ?_)
      · apply congrArg (pathEval _ _ _ _ _)
        funext l
        by_cases ok : kept erase i L s t l
        · simp only [ok,true_and,ite_true,F,mul_sum]
          apply sum_congr rfl
          intro x _
          by_cases er : erase (a (pairView i t l) x) s <;> simp [er] ; ring
        · simp [ok]
      · apply congrArg (pathEval _ _ _ _ _)
        funext l
        unfold F b
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        split <;> ring
    · simp only [pathEval,ite_eq_left (Nat.zero_le t),pair_next]
      refine bound.trans ?_
      rw [pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left cost hg)
      rw [← path_scale]
      exact path_mono d q 0 t h hq fun l _ => ha (pairView i t l)

end SparseParity

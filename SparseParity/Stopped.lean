module
public import SparseParity.Restart
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W R A : Type} [Fintype R] [Inhabited R]
variable (d : StreamEdge W R) (q p : R → ℝ) (H : ℝ) (h : History W R)

def clipped (t b : ℕ) (f : History W R → ℝ) :=
  pathEval d p 0 t h (fun l => if passed d q p H 0 b l then f l else 0)

def viewBound (t b : ℕ) (C : ℝ) (v : History W R → A) :=
  ∀ g : A → W → ℝ, (∀ z w, 0 ≤ g z w) →
    clipped d q p H h t b (fun l => g (v l) (l t).1) ≤
      C * pathEval d q 0 t h (fun l => g (v l) (l t).1)

def adapted (t : ℕ) (v : History W R → A) : Prop :=
  ∀ l m, (∀ j ≤ t, l j = m j) → v l = v m

theorem view_start : viewBound d q p H h 0 1 1 (fun _ => ()) := by
  intro g _
  have ok : passed d q p H 0 1 h := fun i j _ hi hj => by omega
  simp [clipped,pathEval,ok]

theorem pass_past (a : ℕ) (l m : History W R) (eq : ∀ j ≤ a, l j = m j) :
    passed d q p H 0 (a+1) l → passed d q p H 0 (a+1) m := by
  intro ok i j hi ij hj
  rw [← eq i (by omega),← eq j (by omega)]
  exact ok i j hi ij hj

theorem view_row (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (ratio : ∀ x, p x ≤ 2*q x)
    {a b : ℕ} (hb : a+1 ≤ b) {C : ℝ} {v : History W R → A}
    (hv : adapted a v) (prior : viewBound d q p H h a (a+1) C v) :
    viewBound d q p H h (a+1) b (2*C) (fun l => (v l,(l a).1,(l (a+1)).2)) := by
  intro g hg
  let G := fun z u => ∑ x, q x * g (z,u,x) (d a u x)
  have pos (z u) : 0 ≤ G z u := sum_nonneg fun x _ => mul_nonneg (hq x) (hg _ _)
  have old (l x) (j : ℕ) (hj : j ≤ a) : advance d a l x j = l j := by
    simp [advance,show j ≠ a+1 by omega]
  have e (l x) : v (advance d a l x) = v l := hv _ _ (old l x)
  have new (l x) : advance d a l x (a+1) = (d a (l a).1 x,x) := by simp [advance]
  have ref : pathEval d q 0 (a+1) h (fun l => g (v l,(l a).1,(l (a+1)).2) (l (a+1)).1) =
      pathEval d q 0 a h (fun l => G (v l) (l a).1) := by
    rw [pathEval,ite_eq_left (Nat.zero_le _)]
    apply congrArg (pathEval d q 0 a h)
    funext l
    simp only [e,old l _ a le_rfl,G,new]
  rw [ref,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prior G pos) (by norm_num : (0:ℝ) ≤ 2))
  unfold clipped
  rw [pathEval,ite_eq_left (Nat.zero_le _),← path_scale]
  apply path_mono d p 0 a h hp
  intro l _
  by_cases ok : passed d q p H 0 (a+1) l
  · rw [ite_eq_left ok]
    unfold G
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hp x))
      (mul_le_mul_of_nonneg_right (ratio x) (hg _ _))
    split
    · simp only [e,old l _ a le_rfl,new,le_refl]
    · exact hg _ _
  · rw [ite_eq_right ok,mul_zero]
    apply sum_nonpos
    intro x _
    have ne : ¬ passed d q p H 0 b (advance d a l x) := fun s =>
      ok (pass_past d q p H a _ _ (old l x) (pass_part d q p H le_rfl hb s))
    rw [ite_eq_right ne,mul_zero]

variable [Fintype W]

omit [Inhabited R] in
theorem endpoint_mix (a t : ℕ) (f : W → ℝ) (E : History W R → Prop) :
    pathEval d q a t h (fun l => if E l then f (l t).1 else 0) =
      ∑ w, f w * massOf d q a t h (fun l => (l t).1 = w ∧ E l) := by
  unfold massOf
  simp_rw [← path_scale]
  rw [← path_sum]
  apply congrArg (pathEval d q a t h)
  funext l
  by_cases e : E l <;> simp [e]

theorem stopped_test (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hH : 1 ≤ H)
    (a t : ℕ) (hat : a ≤ t) (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) :
    pathEval d p a t h (fun l => if passed d q p H a (t+1) l then f (l t).1 else 0) ≤
      H * pathEval d q a t h (fun l => f (l t).1) := by
  rw [endpoint_mix d p h a t f]
  have e := endpoint_mix d q h a t f (fun _ => 0 = (0:ℕ))
  simp only [ite_true,and_true] at e
  rw [e,mul_sum]
  apply sum_le_sum
  intro w _
  rw [mul_left_comm H]
  exact mul_le_mul_of_nonneg_left (stopped_endpoint d q p H hq hp hH a t hat h w) (hf w)

theorem view_segment (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hH : 1 ≤ H)
    {a t : ℕ} (hat : a ≤ t) {C : ℝ} {v : History W R → A}
    (hv : adapted a v) (prior : viewBound d q p H h a (a+1) C v) :
    viewBound d q p H h t (t+1) (H*C) (fun l => (v l,(l a).1)) := by
  intro g hg
  let G := fun z u => pathEval d q a t (seed R u) (fun m => g (z,u) (m t).1)
  have pos (z u) : 0 ≤ G z u := path_pos d q a t _ hq fun _ => hg _ _
  have restart (l : History W R) : pathEval d q a t l (fun m => g (v l,(l a).1) (m t).1) =
      G (v l) (l a).1 := by
    apply path_restart d q a t l hat (seed R (l a).1) rfl
    intro m n _ _ eq
    rw [eq t hat le_rfl]
  have ref : pathEval d q 0 t h (fun l => g (v l,(l a).1) (l t).1) =
      pathEval d q 0 a h (fun l => G (v l) (l a).1) := by
    rw [path_cut d q 0 t h a (Nat.zero_le _) hat]
    apply congrArg (pathEval d q 0 a h)
    funext l
    rw [← restart]
    apply path_restart d q a t l hat l rfl
    intro m n hm _ eq
    rw [hv m l hm,hm a le_rfl,eq t hat le_rfl]
  rw [ref,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prior G pos) (by linarith : 0 ≤ H))
  unfold clipped
  rw [path_cut d p 0 t h a (Nat.zero_le _) hat,← path_scale]
  apply path_mono d p 0 a h hp
  intro l _
  by_cases ok : passed d q p H 0 (a+1) l
  · simp only [ite_eq_left ok]
    rw [← restart]
    refine le_trans ?_ (stopped_test d q p H l hq hp hH a t hat (g (v l,(l a).1)) (hg _))
    apply path_mono d p a t l hp
    intro m hm
    rw [hv m l hm,hm a le_rfl]
    split
    next e => rw [ite_eq_left (pass_part d q p H (Nat.zero_le a) le_rfl e)]
    · split
      · exact hg _ _
      · exact le_rfl
  · rw [ite_eq_right ok,mul_zero]
    have z := path_scale d p a t l 0 (fun _ => 1)
    simp only [zero_mul] at z
    refine le_trans ?_ z.le
    apply path_mono d p a t l hp
    intro m hm
    have ne : ¬ passed d q p H 0 (t+1) m := fun s =>
      ok (pass_past d q p H a _ _ hm (pass_part d q p H le_rfl (by omega) s))
    rw [ite_eq_right ne]

end SparseParity

module
public import SparseParity.Optimized
public import SparseParity.SparseInterval
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SparseParity
variable {W : Type} {n k a r : ℕ}

def replaceRow (x : Sample n a r) (i : Fin a) (j : Fin r) (z : Cube n) :=
  Function.update x i (Function.update (x i) j z)

def uniformMean {X : Type} [Fintype X] (f : X → ℝ) :=
  (∑ x, f x) / Fintype.card X

theorem fresh_draw (i : Fin a) (j : Fin r) (f : Sample n a r → ℝ) :
    uniformMean f = uniformMean (fun x => ∑ z, cubeLaw z * f (replaceRow x i j z)) := by
  let swap := fun p : Sample n a r × Cube n => (replaceRow p.1 i j p.2,p.1 i j)
  have inv : Function.Involutive swap := by
    rintro ⟨x,z⟩
    simp [swap,replaceRow]
  have eq := Fintype.sum_equiv inv.toPerm (fun p => f (swap p).1) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  unfold uniformMean
  congr 1
  unfold cubeLaw
  simp_rw [← mul_sum]
  change _ = 1/(2:ℝ)^n * ∑ x, ∑ z, f (swap (x,z)).1
  rw [eq]
  simp [Cube,← mul_sum]

theorem path_congr {R : Type} [Fintype R] (d e : StreamEdge W R) (p : R → ℝ)
    (h : History W R) (t : ℕ) (same : ∀ i < t, d i = e i) (g : History W R → ℝ) :
    pathEval d p 0 t h g = pathEval e p 0 t h g := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    simp only [pathEval,ite_eq_left (Nat.zero_le t),advance,same t (by omega)]
    exact ih (fun i hi => same i (by omega)) _

def represented (t : ℕ) (f : Sample n a r → Support n k → W) :=
  ∃ (d : StreamEdge W (Row n)) (root : W) (finish : W → W),
    ∀ s (g : W → ℝ), uniformMean (fun x => g (f x s)) =
      pathEval d (trueWeight s) 0 t (seed _ root) (fun l => g (finish (l t).1))

theorem represented_next {t : ℕ} {f : Sample n a r → Support n k → W}
    (prior : represented t f) (i : Fin a) (j : Fin r) (edge : W → Cube n → Bool → W)
    (fresh : ∀ x s z, f (replaceRow x i j z) s = f x s) :
    represented (t+1) (fun x s => edge (f x s) (x i j) (parity s (x i j))) := by
  obtain ⟨d,root,finish,law⟩ := prior
  let e := Function.update d t (fun w row => edge (finish w) row.1 row.2)
  refine ⟨e,root,id,?_⟩
  intro s g
  rw [fresh_draw i j,pathEval,ite_eq_left (Nat.zero_le _)]
  rw [path_congr e d _ _ t (fun u hu => Function.update_of_ne hu.ne _ _)]
  simp_rw [fresh]
  let G := fun w => planted s (fun z y => g (edge w z y))
  refine Eq.trans ?_ ((law s G).trans ?_)
  · apply congrArg uniformMean
    funext x
    simp [replaceRow,G,planted]
  · apply congrArg (pathEval _ _ _ _ _)
    funext l
    rw [row_true]
    simp [advance,e,G]

theorem represented_finish {t : ℕ} {f : Sample n a r → Support n k → W}
    (prior : represented t f) (finish : W → W) :
    represented t (fun x s => finish (f x s)) := by
  obtain ⟨d,root,g,law⟩ := prior
  exact ⟨d,root,finish ∘ g,fun s u => law s (u ∘ finish)⟩

theorem represented_start (w : W) :
    represented (n := n) (a := a) (r := r) (k := k) 0 (fun _ _ => w) := by
  refine ⟨fun _ v _ => v,w,id,fun _ _ => ?_⟩
  simp [uniformMean,pathEval,seed]

theorem fold_fixed {I : Type} (l : List I) (f g : W → I → W) (w : W)
    (eq : ∀ v i, i ∈ l → f v i = g v i) : l.foldl f w = l.foldl g w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,eq w i (by simp)]
    exact ih _ (fun v j hj => eq v j (by simp [hj]))

def prefixRun (P : Program n k a r W) (l : List (Fin a)) (x : Sample n a r) (s : Support n k) :=
  l.foldl (runBlock P x (labels s x)) P.1

theorem prefix_fresh (P : Program n k a r W) (l : List (Fin a)) (i : Fin a)
    (hi : i ∉ l) (x : Sample n a r) (s : Support n k) (j : Fin r) (z : Cube n) :
    prefixRun P l (replaceRow x i j z) s = prefixRun P l x s := by
  unfold prefixRun
  apply fold_fixed
  intro w u hu
  have ne : u ≠ i := fun e => hi (e ▸ hu)
  simp [runBlock,replaceRow,labels,ne]

theorem prefix_repr (P : Program n k a r W) (l : List (Fin a)) (hl : l.Nodup) :
    represented (l.length*r) (prefixRun P l) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact represented_start (n := n) (k := k) (a := a) (r := r) P.1
  | append_singleton l i ih =>
    obtain ⟨nd,hi⟩ : l.Nodup ∧ i ∉ l := by simpa [and_comm] using List.nodup_reverse.mpr hl
    let step := fun (x : Sample n a r) (s : Support n k) w j => P.2.1 i j w (x i j) (parity s (x i j))
    let f := fun (u : List (Fin r)) x s => u.foldl (step x s) (prefixRun P l x s)
    have block (u : List (Fin r)) (hu : u.Nodup) :
        represented (l.length*r + u.length) (f u) := by
      induction u using List.reverseRecOn with
      | nil => exact ih nd
      | append_singleton u j prev =>
        obtain ⟨un,jj⟩ : u.Nodup ∧ j ∉ u := by simpa [and_comm] using List.nodup_reverse.mpr hu
        have fresh (x s z) : f u (replaceRow x i j z) s = f u x s := by
          unfold f
          rw [prefix_fresh P l i hi]
          apply fold_fixed
          intro w v hv
          have ne : v ≠ j := fun e => jj (e ▸ hv)
          simp [step,replaceRow,ne]
        simpa only [f,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
          List.length_singleton,← Nat.add_assoc] using
          represented_next (prev un) i j (P.2.1 i j) fresh
    have b := represented_finish (block (List.finRange r) (List.nodup_finRange r)) (P.2.2.1 i)
    unfold prefixRun
    simpa only [prefixRun,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.add_mul,one_mul,List.length_finRange,f,step,runBlock,labels] using b

theorem compile_program (P : Program n k a r W) :
    ∃ (d : StreamEdge W (Row n)) (root : W) (out : W → Support n k),
      ∀ s, identify P s =
        massOf d (trueWeight s) 0 (a*r) (seed _ root) (fun l => out (l (a*r)).1 = s) := by
  have e := prefix_repr P (List.finRange a) (List.nodup_finRange a)
  rw [List.length_finRange] at e
  obtain ⟨d,root,finish,law⟩ := e
  refine ⟨d,root,P.2.2.2 ∘ finish,?_⟩
  intro s
  have h := law s (fun w => if P.2.2.2 w = s then 1 else 0)
  unfold uniformMean at h
  rw [sum_boole] at h
  refine h.trans ?_
  unfold massOf
  apply congrArg (pathEval _ _ _ _ _)
  funext l
  by_cases hit : P.2.2.2 (finish (l (a*r)).1) = s <;> simp [hit]

end SparseParity

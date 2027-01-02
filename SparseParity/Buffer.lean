module
public import SparseParity.Program
@[expose] public section
noncomputable section
open Finset
namespace SparseParity

variable {n k b a r : ℕ}

def inside (B : Support n b) (k : ℕ) : Finset (Support n k) :=
  univ.filter fun s => s.val ⊆ B.val

theorem inside_card (B : Support n b) (k : ℕ) : (inside B k).card = b.choose k := by
  conv_rhs => rw [← weight B, ← card_powersetCard]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hi).2,weight i⟩
  · intro i _ j _ h; exact Subtype.ext h
  · intro t ht
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
    exact ⟨⟨t,mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩,mem_filter.mpr ⟨mem_univ _,sub⟩,rfl⟩

def orderBlock (B : Support n b) : ↥B.val ≃ Fin b :=
  B.val.equivFin.trans (finCongr (weight B))

def restrictRow (B : Support n b) (x : Cube n) : Cube b :=
  fun i => x ((orderBlock B).symm i).val

def inflateRow (B : Support n b) (x : Cube b) : Cube n :=
  fun i => if h : i ∈ B.val then x (orderBlock B ⟨i,h⟩) else false

theorem local_parity (B : Support n b) (t : Support n k) (ht : t ∈ inside B k)
    (x : Cube n) : parity t (inflateRow B (restrictRow B x)) = parity t x := by
  have eq : walsh t.val (inflateRow B (restrictRow B x)) = walsh t.val x := by
    apply prod_congr rfl
    intro i hi
    have h : i ∈ B.val := (mem_filter.mp ht).2 hi
    simp [inflateRow,restrictRow,h]
  simp [parity,eq]

abbrev Buffer (b r : ℕ) := Fin r → Cube b × Bool
abbrev Store (n k b r : ℕ) := Support n k ⊕ Buffer b r

theorem store_size (n k b r : ℕ) :
    Fintype.card (Store n k b r) = n.choose k + 2^(r*(b+1)) := by
  rw [Fintype.card_sum,support_card]
  simp [Buffer,Cube,pow_succ, pow_mul, Nat.mul_comm r (b+1)]

def fits (B : Support n b) (u : Buffer b r) (t : Support n k) :=
  t ∈ inside B k ∧ ∀ j, parity t (inflateRow B (u j).1) = (u j).2

def finish (B : Support n b) (w : Store n k b r) : Store n k b r := by
  classical
  exact match w with
  | .inl t => .inl t
  | .inr u => if h : ∃ t : Support n k, fits B u t then .inl h.choose else .inr u

def saveRow (B : Support n b) (j : Fin r) (w : Store n k b r)
    (x : Cube n) (y : Bool) : Store n k b r :=
  match w with
  | .inl t => .inl t
  | .inr u => .inr (Function.update u j (restrictRow B x,y))

def learner (B : Fin a → Support n b) (fallback : Support n k) (r : ℕ) :
    Program n k a r (Store n k b r) :=
  (.inr (fun _ => (fun _ => false,false)),fun i => saveRow (B i),fun i => finish (B i),
    Sum.elim id (fun _ => fallback))

theorem overwrite {Y : Type} (u v : Fin r → Y) :
    (List.finRange r).foldl (fun w j => Function.update w j (v j)) u = v := by
  have aux (l : List (Fin r)) (w : Fin r → Y) (i : Fin r) :
      l.foldl (fun z j => Function.update z j (v j)) w i = if i ∈ l then v i else w i := by
    induction l generalizing w with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons, ih]
      by_cases h : i = j <;> simp [h]
  funext i
  rw [aux, ite_eq_left (List.mem_finRange _)]

def batch (B : Fin a → Support n b) (x : Sample n a r) (y : Layer a r) (i : Fin a) :
    Buffer b r := fun j => (restrictRow (B i) (x i j),y i j)

theorem block_semantics (B : Fin a → Support n b) (fallback : Support n k)
    (x : Sample n a r) (y : Layer a r) (w : Store n k b r) (i : Fin a) :
    runBlock (learner B fallback r) x y w i =
    finish (B i) (Sum.map id (fun _ => batch B x y i) w) := by
  let step := fun (z : Store n k b r) j => saveRow (B i) j z (x i j) (y i j)
  have aux (l : List (Fin r)) (v : Store n k b r) :
      l.foldl step v = Sum.map id (fun u => l.foldl
        (fun z j => Function.update z j (batch B x y i j)) u) v := by
    induction l generalizing v with
    | nil => cases v <;> rfl
    | cons j l ih =>
      rw [List.foldl_cons, ih]
      cases v <;> rfl
  change finish (B i) ((List.finRange r).foldl step w) = _
  rw [aux]
  simp_rw [overwrite]

theorem accepted (B : Fin a → Support n b) (fallback : Support n k)
    (x : Sample n a r) (y : Layer a r)
    (existsFit : ∃ i, ∃ t : Support n k, fits (B i) (batch B x y i) t) :
    ∃ i, fits (B i) (batch B x y i)
      ((learner B fallback r).2.2.2 (leaf (learner B fallback r) x y)) := by
  let P := learner B fallback r
  let fit := fun i (t : Support n k) => fits (B i) (batch B x y i) t
  have held (l : List (Fin a)) (t : Support n k) :
      l.foldl (runBlock P x y) (.inl t) = .inl t := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons,block_semantics]
      exact ih
  have aux (l : List (Fin a)) (u : Buffer b r)
      (ok : ∃ i ∈ l, ∃ t, fit i t) :
      ∃ i t, fit i t ∧ l.foldl (runBlock P x y) (.inr u) = .inl t := by
    induction l generalizing u with
    | nil => simp at ok
    | cons i l ih =>
      rw [List.foldl_cons,block_semantics]
      change ∃ j t, fit j t ∧ l.foldl (runBlock P x y)
        (finish (B i) (.inr (batch B x y i))) = .inl t
      by_cases h : ∃ t : Support n k, fits (B i) (batch B x y i) t
      · exact ⟨i,h.choose,h.choose_spec,by
          simp only [finish]
          rw [dite_eq_left h]
          exact held _ _⟩
      · unfold finish
        simp only [dite_eq_right h]
        apply ih
        obtain ⟨j,hj,t,ht⟩ := ok
        rcases List.mem_cons.mp hj with eq|hj
        · subst j; exact False.elim (h ⟨t,ht⟩)
        · exact ⟨j,hj,t,ht⟩
  obtain ⟨i,t,h⟩ := existsFit
  obtain ⟨j,v,hv,e⟩ := aux (List.finRange a) (fun _ => (fun _ => false,false))
    ⟨i,List.mem_finRange _,t,h⟩
  have eq : leaf P x y = .inl v := e
  change ∃ j, fit j (P.2.2.2 (leaf P x y))
  rw [eq]
  exact ⟨j,hv⟩

end SparseParity

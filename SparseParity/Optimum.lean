module
public import SparseParity.Flatten
public import SparseParity.Parameters
public import SparseParity.Sequential
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SparseParity
variable {W C : Type} {n k a r M T : ℕ}

/-- Finite random selection of programs. Each support may be required to
succeed separately, or only the mean under the uniform prior. -/
def feasible (n k M T : ℕ) (each : Bool) :=
  ∃ (a r : ℕ) (W C : Type) (_ : Fintype W) (_ : Fintype C)
    (p : C → ℝ) (P : C → Program n k a r W),
    a*r = T ∧ Fintype.card W ≤ 2^M ∧ (∀ c, 0 ≤ p c) ∧ (∑ c, p c = 1) ∧
      (if each then ∀ s, ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ∑ c, p c * identify (P c) s
       else ((2:ℕ):ℝ)/((3:ℕ):ℝ) ≤ ∑ c, p c * average (P c))

def optimum (n k M : ℕ) (each : Bool) :=
  if h : ∃ t, feasible n k M t each then Nat.find h else 0

theorem optimum_spec (each : Bool) (ok : feasible n k M T each) :
    feasible n k M (optimum n k M each) each ∧ optimum n k M each ≤ T := by
  have ex : ∃ t, feasible n k M t each := ⟨T,ok⟩
  unfold optimum
  rw [dite_eq_left ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex ok⟩

theorem mean_success [Fintype C] (kn : k ≤ n) (p : C → ℝ) (P : C → Program n k a r W)
    (each : ∀ s, 2/3 ≤ ∑ c, p c * identify (P c) s) :
    2/3 ≤ ∑ c, p c * average (P c) := by
  have h := sum_le_sum (s := univ) fun s _ => each s
  rw [sum_const,card_univ,support_card,nsmul_eq_mul,sum_comm] at h
  unfold average
  simp_rw [div_eq_mul_inv,← mul_assoc,mul_sum,← sum_mul]
  rw [← div_eq_mul_inv _ (n.choose k:ℝ),le_div_iff₀ (by exact_mod_cast Nat.choose_pos kn : (0:ℝ) < n.choose k)]
  simpa only [div_eq_mul_inv,mul_comm ((n.choose k):ℝ)] using h

theorem deterministic_feasible [Fintype W] (P : Program n k a r W)
    (kn : k ≤ n) (width : Fintype.card W ≤ 2^M) (success : ∀ s, 2/3 ≤ identify P s) (each : Bool) :
    feasible n k M (a*r) each := by
  let p := fun _ : Unit => (1:ℝ)
  let Q := fun _ : Unit => P
  have e (s) : 2/3 ≤ ∑ c, p c * identify (Q c) s := by simpa [p,Q] using success s
  exact ⟨a,r,W,Unit,inferInstance,inferInstance,p,Q,rfl,width,fun _ => zero_le_one,
    by simp [p],by split; exact e; exact mean_success kn p Q e⟩

theorem feasible_program (kn : k ≤ n) (each : Bool) (ok : feasible n k M T each) :
    ∃ (a r : ℕ) (W : Type) (_ : Fintype W) (P : Program n k a r W),
      a*r = T ∧ Fintype.card W ≤ 2^M ∧ 2/3 ≤ average P := by
  obtain ⟨a,r,W,C,fw,fc,p,P,len,width,pos,total,h⟩ := ok
  have avg : 2/3 ≤ ∑ c, p c * average (P c) := by
    split at h
    · exact mean_success kn p P h
    · exact h
  have ne : (univ : Finset C).Nonempty := by
    by_contra z
    rw [not_nonempty_iff_eq_empty.mp z,sum_empty] at total
    norm_num at total
  obtain ⟨c,_,best⟩ := univ.exists_max_image (fun c => average (P c)) ne
  refine ⟨a,r,W,fw,P c,len,width,avg.trans ?_⟩
  simpa only [← sum_mul,total,one_mul] using sum_le_sum (s := univ) fun i hi =>
    mul_le_mul_of_nonneg_left (best i hi) (pos i)

theorem optimum_cover (b : ℕ) (kb : k ≤ b) (bn : b ≤ n)
    (width : n.choose k + 2^(rowCount (n.choose k)*(b+1)) ≤ 2^M) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
      optimum n k M each ≤ blockCount (n.choose k) (b.choose k)*rowCount (n.choose k) := by
  obtain ⟨size,P,ok⟩ := fixed_blocks n k b kb bn
  exact optimum_spec each (deterministic_feasible P (kb.trans bn) (size.trans_le width)
    (fun s => le_trans (by norm_num) (ok s)) each)

theorem optimum_serial (kn : k ≤ n) (width : n.choose k ≤ 2^M) (each : Bool) :
    feasible n k M (optimum n k M each) each ∧
      optimum n k M each ≤ (n.choose k-1)*rowCount (n.choose k) := by
  have hn := Nat.choose_pos kn
  have b : 0 < blockCount (n.choose k) (n.choose k) := by
    have x : (1:ℝ) ≤ n.choose k := by exact_mod_cast hn
    have := log_nonneg x
    unfold blockCount
    apply Nat.ceil_pos.mpr
    positivity
  have acc : 3*(n.choose k-1) ≤ 2^rowCount (n.choose k) := by
    refine le_trans ?_ (row_accuracy _ _ hn hn le_rfl)
    exact Nat.mul_le_mul (by omega) (by omega)
  have size : n.choose k = (n.choose k-1)+1 := by omega
  obtain ⟨P,ok⟩ := smallest_width n k _ _ size acc
  exact optimum_spec each (deterministic_feasible P kn
    (by rw [Fintype.card_fin,← size]; exact width) ok each)

theorem feasible_lower (hk : 0 < k) (kn : k ≤ n) (hn : 3 ≤ n.choose k)
    (each : Bool) (ok : feasible n k M T each) :
    2*n.choose k ≤ 3*min (2^T) (2^M) ∧
    (n.choose k:ℝ)/(18*(rowDenom M k)^k) ≤ T ∧
    1/18 * ((n:ℝ)/(2*exp 1*(k+M*log 2)))^k ≤ T ∧
    ∀ (r m : ℕ), r ≤ k → ∀ H : ℝ, 1 ≤ H →
      (2:ℝ)/3*n.choose k ≤ H + ∑ j ∈ range T, ((j+1:ℕ):ℝ) *
        ((n.choose k:ℝ) * intervalFactor 1 H (2^M) (j+1) m +
          ((j+1:ℕ):ℝ)*sparseCost n k r m H (j+1)) := by
  obtain ⟨a,b,W,fw,P,rfl,width,success⟩ := feasible_program kn each ok
  have hn' : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos kn
  obtain ⟨d,u,out,eq⟩ := compile_program P
  have pr : 2/3 ≤ streamSuccess d u (a*b) out := by
    unfold average at success
    simp_rw [eq] at success
    exact success
  have hl := successful_lower d u _ out hk kn hn M width pr
  refine ⟨?_,hl.1,hl.2,?_⟩
  · have h := success.trans (counting_lower P)
    rw [le_div_iff₀ hn'] at h
    have e : 2*n.choose k ≤ 3*min (2^(a*b)) (Fintype.card W) := by
      exact_mod_cast (show (2:ℝ)*n.choose k ≤ 3*(↑(min (2^(a*b)) (Fintype.card W)):ℝ) by linarith)
    exact e.trans (Nat.mul_le_mul_left _ (min_le_min le_rfl width))
  · intro r m rk H hh
    unfold streamSuccess at pr
    rw [le_div_iff₀ hn'] at pr
    refine pr.trans ((sparse_interval d _ rk kn m H hh _ out).trans ?_)
    apply add_le_add_right
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold intervalFactor
    apply rpow_le_rpow (by positivity) _ (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast width) 2)
        (by positivity)) (by positivity)

end SparseParity

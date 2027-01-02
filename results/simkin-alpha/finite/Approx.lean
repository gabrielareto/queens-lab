module
public import Price

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Approximation of the infimum of all finite R3 profiles, for each order
   at least 1224. Both the domain and the witness are at the indicated size.
   The weighted balance calculation follows Base.lean and Price.lean. -/
open Real Finset QueensEntropy QD.Queens.StartFit
open QD.Queens (Label labels support rowTag colTag)
noncomputable section
namespace Border.Approx
variable {n : ℕ} {x : Label n → ℝ}

def A (x : Label n → ℝ) : ℝ := 1 - reduced n x / (n:ℝ)
def matrix (x : Label n → ℝ) (i j : Fin n) : ℝ := Price.q x (i,j)
def admissible (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
  (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k : ℕ, 0 < slack p k)

theorem feasible (hn : 1224 ≤ n) (hx : Fitted x) : admissible (matrix x) := by
  refine ⟨fun i j => Price.qpos hn x (i,j),Price.row hx,Price.col hx,
    Price.reflection hn hx,fun k => ?_⟩
  unfold matrix
  rw [Price.slack_eq hx]
  exact exp_pos _

lemma value (hn : 1224 ≤ n) (hx : Fitted x) :
    A x = 3 + (∑ i, x i)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [A,reduced,objective,cell_total x hx.balanced,diag_total (by omega) x hx.balanced]
  field_simp
  ring

theorem member (hn : 1224 ≤ n) (hx : Fitted x) : A x ∈ Border.costs := by
  rw [value hn hx]
  exact Price.attained hn hx

theorem matrix_cost (hn : 1224 ≤ n) (hx : Fitted x) :
    QueensEntropy.cost (matrix x) = A x := by
  have E (i : Label n) : x i * QD.load (support univ) (prices x) i + slacks x i * x i = x i := by
    linarith only [congrArg (fun t => x i * t) (hx.balanced i)]
  have sumE := sum_congr (s₁:=univ) rfl (fun i _ => E i)
  rw [sum_add_distrib, QD.dot_load, Fintype.sum_sum_type (fun i => slacks x i * x i),cells] at sumE
  have W : (∑ i, ∑ j, Price.q x (i,j) * QD.along x (labels (i,j))) +
      (∑ l : Diag n, exp (x (.inr l)) * x (.inr l)) = ∑ i, x i := by
    simpa only [slacks,zero_mul,sum_const_zero,zero_add,Price.q] using sumE
  rw [value hn hx,QueensEntropy.cost]
  have sh (k : ℕ) : slack (matrix x) k = exp (Simkin.posDiag x k) := Price.slack_eq hx k
  simp only [matrix,sh,log_exp,Price.cell_log hn]
  rw [Price.sum_extend hn x (fun y => exp y * y) (by simp)]
  simp only [Label,Diag,Fintype.sum_sum_type,Price.same_diag hn hx,←two_mul] at W ⊢
  rw [W]

theorem minimum (hn : 1224 ≤ n) (hx : Fitted x)
    (p : Fin n → Fin n → ℝ) (hp : admissible p) : A x ≤ QueensEntropy.cost p := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  obtain ⟨hpos,hr,hc,hrev,hd⟩ := hp
  have H := Simkin.comparison hn0 (show 0 < 1 by decide) (show n = 1*n+0 by simp)
    p hpos hr hc hrev hd (QueensEntropy.cost p) rfl
    (fun i => x (rowTag i)) (fun j => x (colTag j)) (Simkin.posDiag x) (Simkin.negDiag x)
    (fun i => (le_abs_self _).trans (hx.bounded _))
    (fun i => (le_abs_self _).trans (hx.bounded _))
  rw [Simkin.energy_eq hn0,Nat.cast_one,Nat.cast_zero] at H
  rw [A,sub_le_comm, le_div_iff₀ hn']
  linarith only [H]

theorem bounds (hn : 1224 ≤ n) (hx : Fitted x) :
    0 ≤ A x - Border.alpha ∧ A x - Border.alpha ≤ Border.K/(n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rw [sub_nonneg,A,le_sub_comm,div_le_iff₀ hn']
    linarith only [Price.upper hn hx]
  · have H := Border.finite_bridge hn hx
    rw [A,sub_right_comm,sub_le_comm,le_div_iff₀ hn']
    rw [sub_mul,show Border.K/(n:ℝ)^2 * n = Border.K/n by field_simp]
    linarith only [H]

theorem witness (hn : 1224 ≤ n) :
    ∃ x : Label n → ℝ, Fitted x ∧ admissible (matrix x) ∧
      QueensEntropy.cost (matrix x) = A x ∧ A x ∈ Border.costs ∧
      (∀ p : Fin n → Fin n → ℝ, admissible p → A x ≤ QueensEntropy.cost p) ∧
      0 ≤ A x - Border.alpha ∧ A x - Border.alpha ≤ Border.K/(n:ℝ)^2 := by
  obtain ⟨x,hx⟩ := fittedAllOrders hn
  exact ⟨x,hx,feasible hn hx,matrix_cost hn hx,member hn hx,minimum hn hx,bounds hn hx⟩


/-- Doubling amplifies any excess over the fixed point 2K/3. -/
private def excess (x : Label n → ℝ) :=
  3*(n:ℝ)*(n*(1-Border.alpha)-reduced n x) - 2*Border.K

private lemma excess_cap (hn : 1224 ≤ n) (hx : Fitted x) :
    excess x ≤ Border.K := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have H := mul_le_mul_of_nonneg_left (Border.finite_bridge hn hx) hn'.le
  rw [mul_sub (n:ℝ) _ (Border.K/n), mul_div_cancel₀ _ hn'.ne'] at H
  unfold excess
  linarith only [H]

private lemma amplify (hn : 1224 ≤ n) (hx : Fitted x) {y : Label (2*n) → ℝ} (hy : Fitted y) :
    4 * excess x ≤ excess y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have H := mul_le_mul_of_nonneg_left (Border.doubled hn hx hy) hn'.le
  rw [mul_div_cancel₀ _ hn'.ne'] at H
  unfold excess
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [H]

private lemma iterate_cap (hn : 1224 ≤ n) (hx : Fitted x) (j : ℕ) :
    (4:ℝ)^j * excess x ≤ Border.K := by
  induction j generalizing n with
  | zero => simpa using excess_cap hn hx
  | succ j ih =>
    obtain ⟨y,hy⟩ := fittedAllOrders (n:=2*n) (by omega)
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (amplify hn hx hy) (by positivity)).trans
      (ih (n:=2*n) (by omega) hy)

theorem improved (hn : 1224 ≤ n) (hx : Fitted x) :
    0 ≤ A x - Border.alpha ∧ A x - Border.alpha ≤ 2*Border.K/(3*(n:ℝ)^2) := by
  refine ⟨(bounds hn hx).1,?_⟩
  have H : excess x ≤ 0 := by
    by_contra! h
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (Border.K / excess x) (by norm_num : (1:ℝ)<4)
    exact (not_lt_of_ge (iterate_cap hn hx j)) ((div_lt_iff₀ h).mp hj)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold excess at H
  unfold A
  field_simp
  linarith only [H]

end Border.Approx

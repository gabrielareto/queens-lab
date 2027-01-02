module
public import Lift
public import Profile

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Based on R3.H2 and A000170, see SOURCES.md.
The target uses the infimum of the finite R3 profiles. No entropy estimate, root limit
or restriction to multiples of four is required for the lower bound. -/
noncomputable section
namespace Border
open QD QD.Queens QD.Queens.StartFit Finset Real Filter OMA.S_oeis_a000170

def costs : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
  let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
  (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
  (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
  c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
    2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}

def K : ℝ := exp (4*76)^2 / exp (-76)^2
lemma Kpos : 0 < K := by unfold K; positivity

variable {n : ℕ} {x : Label n → ℝ}
theorem doubled (hn : 1224 ≤ n) (hx : Fitted x) {y : Label (2*n) → ℝ}
    (hy : Fitted y) :
    reduced (2*n) y - 2*reduced n x ≤ K / n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (doubled_trial x y hx.balanced hx.bounded hy.optimal).bound (exp_pos _)
    rw [Nat.cast_succ]
    exact h

def defect (c : ℝ) (n : ℕ) (x : Label n → ℝ) : ℝ :=
  n*(1-c) - reduced n x - K/n

lemma growth (c : ℝ) (hn : 1224 ≤ n) (hx : Fitted x) {y : Label (2*n) → ℝ}
    (hy : Fitted y) : 2*defect c n x ≤ defect c (2*n) y := by
  have H := doubled hn hx hy
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold defect
  rw [Nat.cast_mul,Nat.cast_ofNat,show K / (2 * (n:ℝ)) = K / n / 2 by field_simp]
  linarith only [H,div_pos Kpos h]

lemma iterate (c : ℝ) (hn : 1224 ≤ n) (hx : Fitted x) (j : ℕ) :
    ∃ (N : ℕ) (y : Label N → ℝ), 1224 ≤ N ∧ Fitted y ∧
      (2:ℝ)^j * defect c n x ≤ defect c N y := by
  induction j with
  | zero => exact ⟨n,x,hn,hx,by simp⟩
  | succ j ih =>
    obtain ⟨N,y,hN,hy,e⟩ := ih
    obtain ⟨z,hz⟩ := fittedAllOrders (n:=2*N) (by omega)
    refine ⟨2*N,z,by omega,hz,?_⟩
    rw [pow_succ]
    linarith only [e, growth c hN hy hz]

lemma bounded (c : ℝ) (hc : c ∈ costs) :
    ∃ M : ℝ, ∀ (n : ℕ) (x : Label n → ℝ), 1224 ≤ n → Fitted x → defect c n x ≤ M := by
  obtain ⟨m,hm,p,hp,hr,hs,hrev,hd,he⟩ := hc
  refine ⟨|155-c| * m + (|1-c|+460) * m, ?_⟩
  intro n x hn hx
  have hn' : 0 < n := by omega
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hk := div_pos Kpos hpos
  by_cases h : m ≤ n
  · have eq : n = n/m*m+n%m := (Nat.div_add_mod' n m).symm
    have H := Simkin.comparison hm (Nat.div_pos h hm) eq p hp hr hs hrev hd c he
      (fun i => x (rowTag i)) (fun j => x (colTag j)) (Simkin.posDiag x) (Simkin.negDiag x)
      (fun i => (le_abs_self _).trans (hx.bounded _))
      (fun i => (le_abs_self _).trans (hx.bounded _))
    rw [Simkin.energy_eq hn'] at H
    have E : (n:ℝ) = (↑(n/m):ℝ)*m + ↑(n%m) := by exact_mod_cast eq
    have r : (↑(n%m):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
    have b := mul_le_mul (le_abs_self (155-c)) r (Nat.cast_nonneg _) (abs_nonneg _)
    unfold defect
    linarith only [H,b,hk,E,congrArg (fun z : ℝ => z*c) E,
      show 0 ≤ (|1-c|+460)*(m:ℝ) by positivity]
  · have cap : (n:ℝ) ≤ m := by exact_mod_cast (le_of_not_ge h)
    have b := mul_le_mul (le_abs_self (1-c)) cap (Nat.cast_nonneg _) (abs_nonneg _)
    have bl : -(460:ℝ)*n ≤ reduced n x := by
      unfold reduced objective
      have A : (∑ i, x i) ≤ (6:ℝ)*n*76 := by
        calc
          _ ≤ ∑ _i : Label n, (76:ℝ) := sum_le_sum (fun i _ => (le_abs_self _).trans (hx.bounded i))
          _ ≤ _ := by
            simp only [Label,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
            rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega)]
            push_cast
            linarith
      rw [cell_total x hx.balanced,diag_total (by omega) x hx.balanced]
      linarith
    unfold defect
    linarith only [mul_nonneg (abs_nonneg (155-c)) (Nat.cast_nonneg m : (0:ℝ) ≤ m),bl,b,cap,hk]

theorem profile_bound (hn : 1224 ≤ n) (hx : Fitted x) (c : ℝ) (hc : c ∈ costs) :
    n*(1-c) - K/n ≤ reduced n x := by
  obtain ⟨M,hM⟩ := bounded c hc
  by_contra! h
  have hD : 0 < defect c n x := by unfold defect; linarith only [h]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (M / defect c n x) (by norm_num : (1:ℝ)<2)
  obtain ⟨N,y,hN,hy,hg⟩ := iterate c hn hx j
  exact (not_lt_of_ge (hg.trans (hM N y hN hy))) ((div_lt_iff₀ hD).mp hj)

end Border

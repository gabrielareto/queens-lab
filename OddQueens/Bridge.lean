module

public import OddQueens.Statement
public import OddQueens.Lower

@[expose] public section

/-!
Semantic checks. Root, scales and target are compared as functions on
admissible inputs. The threshold comparison for ordinary armies is valid
for arbitrary real scores, not just for the value in the final theorem.
-/
namespace OddQueens
open OddQueens.Model OddQueens.Opt
open ExactRay.Jet
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem poly_eq (t : ℝ) : ev t ExactRay.P = P t := by
  simp [ev,eval,ExactRay.P,P]
  ring

theorem denominator_eq (t : ℝ) : ev t ExactRay.D = D₁ t := by
  simp [ev,eval,ExactRay.D,D₁]
  ring

theorem slope_eq (t : ℝ) : ev t ExactRay.E = P' t := by
  simp [ev,eval,ExactRay.E,P']
  ring

theorem lossAt_eq (t : ℝ) : RayProof.lossAt t = κ t := by
  rw [RayProof.lossAt,denominator_eq,κ]
  simp [ev,eval,ExactRay.K]
  ring

private theorem shifted (x : ℝ) :
    P x = -95067 + 66498*(x-6) + 84775*(x-6)^2 + 26692*(x-6)^3 +
      3459*(x-6)^4 + 170*(x-6)^5 + (x-6)^6 := by unfold P; ring

theorem greatest {t : ℝ} (h : Tube.Inside t) (z : ev t ExactRay.P = 0) :
    largestRoot t := by
  rw [poly_eq] at z
  refine ⟨z,fun u r => ?_⟩
  by_contra! e
  have a : 0 ≤ t-6 := by linarith only [h.large]
  have b : t-6 ≤ u-6 := by linarith only [e]
  rw [shifted] at z r
  linarith only [z,r,e,pow_le_pow_left₀ a b 2,pow_le_pow_left₀ a b 3,
    pow_le_pow_left₀ a b 4,pow_le_pow_left₀ a b 5,pow_le_pow_left₀ a b 6]

theorem scales {n : ℕ} {t x τ : ℝ} (p : RayProof.Parameters n t x τ) :
    largestRoot t ∧ x = Real.sqrt n ∧ τ = ξ t * Real.sqrt n := by
  have a : x = Real.sqrt n :=
    ((Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) p.pos).mpr p.sq.symm).symm
  have hd := Tube.pos p.inside _ Tube.denom
  rw [denominator_eq] at hd
  have he := Tube.pos p.inside _ Tube.rate_bounds.1
  rw [Tube.rate,ev_mul,ev_mul,ev_mul,ExactRay.ev_X,ev_num, slope_eq,←pow_two] at he
  have h := p.scale
  rw [slope_eq,denominator_eq] at h
  refine ⟨greatest p.inside p.root, a, ?_⟩
  have hy : 0 ≤ ξ t * Real.sqrt n := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have heq : τ ^ 2 = (ξ t * Real.sqrt n) ^ 2 := by
    rw [mul_pow,ξ, Real.sq_sqrt (div_nonneg hd.le he.le),Real.sq_sqrt (Nat.cast_nonneg _),
      div_mul_eq_mul_div, eq_div_iff he.ne',mul_comm]
    exact h
  nlinarith only [p.tau,hy,heq]

theorem parameters_iff (n : ℕ) (t x τ : ℝ) :
    RayProof.Parameters n t x τ ↔
      largestRoot t ∧ x = Real.sqrt n ∧ τ = ξ t * Real.sqrt n := by
  refine ⟨scales,?_⟩
  rintro ⟨g,rfl,rfl⟩
  obtain ⟨s,y,z,p⟩ := RayProof.parameters n RayReal.ivt RayReal.roots
  obtain ⟨l,e,f⟩ := scales p
  have eq : s = t := le_antisymm (g.2 s l.1) (l.2 t g.1)
  rw [eq,e,f,eq] at p
  exact p

/-- At the largest root both denominators are nonzero and the square
root used for the scale is the positive one. -/
theorem scale_spec {t : ℝ} (g : largestRoot t) :
    0 < t ∧ 0 < D₁ t ∧ 0 < P' t ∧ 0 < ξ t ∧
      ξ t ^ 2 = D₁ t / (12*t^2*P' t) := by
  have p := (parameters_iff 0 t _ _).mpr ⟨g,rfl,rfl⟩
  have hp : 0 < t := by linarith only [p.inside.large]
  have hd := Tube.pos p.inside _ Tube.denom
  rw [denominator_eq] at hd
  have he := Tube.pos p.inside _ Tube.rate_bounds.1
  rw [Tube.rate,ev_mul,ev_mul,ev_mul,ExactRay.ev_X,ev_num,slope_eq,←pow_two] at he
  have hdv := div_pos hd he
  exact ⟨hp,hd,pos_of_mul_pos_right he (by positivity),Real.sqrt_pos.mpr hdv, Real.sq_sqrt hdv.le⟩

theorem target_eq {n : ℕ} {t x τ : ℝ} (p : RayProof.Parameters n t x τ) :
    RayProof.target n t τ = T n t := by
  rw [RayProof.target,lossAt_eq,(scales p).2.2,T,← div_div (n:ℝ) 24 t]
  ring

theorem entry_iff {n : ℕ} {t x τ : ℝ} (p : RayProof.Parameters n t x τ) :
    RayProof.Entry n t x τ ↔ test n t (loss n) := by
  unfold RayProof.Entry test loss
  rw [target_eq p,(scales p).2.1,sub_le_iff_le_add]

theorem separated_iff {n : ℕ} (W B : Finset (Fin n × Fin n)) :
    separated W B ↔ ∀ p ∈ W, ∀ q ∈ B, ¬ OnLine p q := by
  unfold separated OnLine
  simp only [not_or]
  constructor <;> intro H p hp q hq <;> specialize H p hp q hq <;> omega

theorem min_iff (n : ℕ) (s : ℝ) :
    s ≤ (A250000 n:ℝ) ↔ ∃ W B : Finset (Fin n × Fin n),
      separated W B ∧ s ≤ W.card ∧ s ≤ B.card := by
  constructor
  · intro l
    obtain ⟨W,B,f,g,p⟩ := maximum n
    exact ⟨W,B,(separated_iff W B).mpr p, f.symm ▸ l, g.symm ▸ l⟩
  · rintro ⟨W,B,h,u,v⟩
    have c : Coexist n W.card B.card := ⟨_,_,rfl,rfl,(separated_iff W B).mp h⟩
    have d : min W.card B.card ≤ A250000 n :=
      le_csSup (common_bound n) (trim c (min_le_left _ _) (min_le_right _ _))
    exact (le_min u v).trans (by exact_mod_cast d)

theorem test_iff_board (n : ℕ) (t h : ℝ) :
    test n t h ↔ BoardTest n t h := by
  rw [test,BoardTest,min_iff,and_comm (a:=∃ W B : Finset (Fin n × Fin n),
     separated W B ∧ T n t - h ≤ W.card ∧ T n t - h ≤ B.card)]

theorem test_exists_iff (n : ℕ) (t : ℝ) :
    (∃ h : ℝ, test n t h) ↔
      2*10^14 ≤ Real.sqrt n ∧ T n t + 200000 - Real.sqrt n/10^9 ≤ (A250000 n:ℝ) := by
  unfold test
  constructor
  · rintro ⟨h,a,b,c⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨Real.sqrt n/10^9 - 200000,by linarith,by linarith,by linarith⟩

theorem necessary {n : ℕ} {t h : ℝ} (p : test n t h) : 4*10^28 ≤ n := by
  have a := ((test_exists_iff n t).mp ⟨_,p⟩).1
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*10^14) a 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at b
  exact_mod_cast (show (4:ℝ)*10^28 ≤ n by linarith only [b])

theorem root_exists : ∃ t, largestRoot t := by
  obtain ⟨t,x,τ,p⟩ := RayProof.parameters 0 RayReal.ivt RayReal.roots
  exact ⟨t,(scales p).1⟩

theorem uniform (n : ℕ) (o : Odd n) (b : 5*10^28 ≤ n)
    (t : ℝ) (g : largestRoot t) : test n t (loss n) := by
  have p := (parameters_iff n t (Real.sqrt n) (ξ t * Real.sqrt n)).mpr ⟨g,rfl,rfl⟩
  exact (entry_iff p).mp (RayReal.entry_at (Nat.odd_iff.mp o) b p)

theorem on_board (n : ℕ) (o : Odd n) (b : 5*10^28 ≤ n)
    (t : ℝ) (g : largestRoot t) : BoardTest n t (loss n) :=
  (test_iff_board n t _).mp (uniform n o b t g)

theorem main : Claim := ⟨root_exists,uniform⟩
end OddQueens

module
public import Foundation

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
section PartPlan
/-! Three penalties on the current state suffice. The budget scale is
independent of the original board except through the cutoff and tilt. -/
noncomputable section
namespace QD.Queens
open Finset Real QD.Queens.Frame
structure Plan where
  t : ℝ
  k : ℝ
  b : ℝ
  V : ℝ
  L : ℕ

namespace Plan
variable (p : Plan)
def C := exp (4*p.t)
def c := exp (-(4*p.t))
def δ := exp (-p.t)
def K := boardK p.C p.c p.δ p.k
def B := 8*p.K*p.C+2
def J := overlapJump p.C p.K
def A := coordDrift p.C p.K
def H := overlapDrift p.C p.K
def D := budgetD p.C p.K

structure Ready : Prop where
  ht : 0 < p.t
  hk : 0 < p.k
  hb : 0 ≤ p.b
  hv : 0 ≤ p.V
  size : 3 ≤ p.L
  many : 10 ≤ p.k * p.L
  bigEnough : big p.C p.K ≤ p.L
  dSmall : jumpD p.C p.K ≤ p.L
  cSmall : p.b * p.B ≤ p.L
  oSmall : p.b * p.J ≤ p.L
  cBudget : p.b*p.A + (p.b*p.B)^2 ≤ p.V
  oBudget : p.b*p.H + (p.b*p.J)^2 ≤ p.V

variable {n : ℕ}
def cost (f : Frame n) :=
  f.levels p.L p.t p.b p.V + f.pairsCost p.L p.k p.b p.V + conflictPenalty p.L p.C f.T f.m
def terminal (n : ℕ) (τ : ℝ) :=
  ∀ f : Frame n, f.atLevel p.C p.c p.δ p.k → f.m = p.L → conflicts f.T = ∅ →
    exp (-τ) ≤ f.ratio

def bill (τ : ℝ) (m : ℕ) := τ + allowance p.L p.D m
end Plan
end QD.Queens
end
end PartPlan

-- Induct.lean
section PartInduct
/-! A deterministic backward comparison. The only assumed estimate for
smaller boards is on conflict-free terminal supports at exactly L. -/
noncomputable section
namespace QD.Queens.Plan
open Finset Real QD.Queens.Frame
variable {n : ℕ} {p : Plan} {f : Frame n} {τ : ℝ} {X W : Family n}

theorem conflict_nn (p : Plan) (f : Frame n) :
    0 ≤ conflictPenalty p.L p.C f.T f.m := by
  unfold conflictPenalty
  positivity

theorem cost_nn (p : Plan) (f : Frame n) : 0 ≤ p.cost f :=
  add_nonneg (add_nonneg (levels_nn f) (pairs_nn f)) (conflict_nn p f)

theorem Ready.strict (r : p.Ready) (a : f.valid) (hl : p.L ≤ f.m) (hc : p.cost f < 1) :
    f.atLevel p.C p.c p.δ p.k := by
  have hp : 0 < (p.L:ℝ) := by exact_mod_cast (show 0 < p.L by have := r.size; omega)
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have ch := lt_of_le_of_lt (le_add_of_nonneg_right (conflict_nn p f)) hc
  apply atLevel_of_bounds a _ r.ht _ r.hk
  · exact bounds_of_levels a r.ht hp he r.hb r.hv
      (lt_of_le_of_lt (le_add_of_nonneg_right (pairs_nn f)) ch)
  · exact pairs_of_cost a hp he r.hb r.hv
      (lt_of_le_of_lt (le_add_of_nonneg_left (levels_nn f)) ch)

theorem Ready.clear (r : p.Ready) (hl : f.m = p.L) (hc : p.cost f < 1) :
    conflicts f.T = ∅ := by
  have hp : 0 < (p.L:ℝ) := by exact_mod_cast (show 0 < p.L by have := r.size; omega)
  have q : conflictPenalty p.L p.C f.T f.m < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (add_nonneg (levels_nn f) (pairs_nn f))) hc
  rw [hl,conflictPenalty,allowance,sub_self,mul_zero,exp_zero,div_self hp.ne',one_pow,
    one_mul,one_mul] at q
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (by exact_mod_cast q : (conflicts f.T).card < 1)))

theorem Ready.step (r : p.Ready) (hl : p.L ≤ f.m) (A : f.atLevel p.C p.c p.δ p.k)
    (D' : f.transition p.C p.c p.δ p.k X W) :
    ∑ x ∈ f.T, f.law x * p.cost (f.child X x) ≤ p.cost f := by
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have cr := levels_step A D' (r.bigEnough.trans he) r.hb (r.cSmall.trans he) r.hv
    r.cBudget p.L p.t
  have ov := pairs_step A D' (r.bigEnough.trans he) r.hb (r.oSmall.trans he) r.hv
    r.oBudget p.L
  simp only [cost,mul_add,sum_add_distrib]
  exact add_le_add (add_le_add cr ov) (Margins.conflictPenalty_step A p.L)

theorem lower {f : Frame n} (r : p.Ready) (endgame : p.terminal n τ) (a : f.valid) (hl : p.L ≤ f.m) :
    reward (p.bill τ f.m) (p.cost f) ≤ f.ratio := by
  by_cases hc : 1 ≤ p.cost f
  · rw [reward,max_eq_right (by linarith : 1-p.cost f ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact f.ratio_nonneg
  have sm := lt_of_not_ge hc
  have A := r.strict a hl sm
  by_cases eq : f.m = p.L
  · have term := endgame f A eq (r.clear eq sm)
    rw [reward,bill,eq,allowance,sub_self,mul_zero,add_zero]
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le ?_) term
    apply pow_le_one₀ (le_max_right _ _)
    exact max_le (sub_le_self _ (cost_nn p f)) zero_le_one
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have sz := r.size.trans hl
  obtain ⟨X,W,D'⟩ := oneQueenDeletion A (r.bigEnough.trans he) sz
    (r.many.trans (mul_le_mul_of_nonneg_left he r.hk.le))
  refine compare A D' (r.dSmall.trans he) p.L τ p.cost (r.step hl A D') ?_
  intro x hx
  have childSize := child_m a hx X
  have sub : p.L ≤ (f.child X x).m := by omega
  have h := lower r endgame (child_valid D' hx) sub
  rw [bill,childSize,Nat.cast_sub (by omega : 1 ≤ f.m),Nat.cast_one] at h
  exact h
termination_by f.m
decreasing_by
  rw [childSize]
  omega

end QD.Queens.Plan
end
end PartInduct

-- Scale.lean
section PartScale
noncomputable section
namespace QD.Queens
open Filter Real
open scoped Topology

theorem polyExpDecay (k : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℕ => (r:ℝ)^k * exp (A - (r:ℝ)*ε)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k (exp_pos (-ε)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  have g := h.const_mul (exp A)
  rw [mul_zero] at g
  apply g.congr'
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [←Real.exp_nat_mul,sub_eq_add_neg,Real.exp_add,mul_neg]
    ring

end QD.Queens
end
end PartScale

-- Schedule.lean
section PartSchedule
/-! A quadratic stopping size permits a linear tilt. The required rates
depend only on the two margin parameters. -/

noncomputable section
namespace QD.Queens.Plan
open Filter

def base (t k : ℝ) : Plan := ⟨t,k,0,0,0⟩

def rate (t k : ℝ) : ℝ :=
  |(base t k).A| + |(base t k).H| + (base t k).B^2 + (base t k).J^2

def schedule (t k : ℝ) (r : ℕ) : Plan := ⟨t,k,r,rate t k * (r:ℝ)^2,r^2⟩

theorem rate_nonneg (t k : ℝ) : 0 ≤ rate t k := by
  unfold rate
  positivity

private theorem cover {r a b R : ℝ} (hr : 1 ≤ r) (ha : |a| + b^2 ≤ R) :
    r*a + (r*b)^2 ≤ R*r^2 := by
  have hn : 0 ≤ r := zero_le_one.trans hr
  calc
    _ ≤ r^2*|a| + (r*b)^2 := by
      have h₂ : r ≤ r^2 := by rw [sq]; exact le_mul_of_one_le_right hn hr
      have h₃ := (mul_le_mul_of_nonneg_left (le_abs_self a) hn).trans
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg a))
      exact add_le_add h₃ le_rfl
    _ = (|a|+b^2)*r^2 := by ring
    _ ≤ R*r^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

theorem scheduled {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    ∀ᶠ r : ℕ in Filter.atTop, (schedule t k r).Ready := by
  let p := base t k
  have ev (x : ℝ) : ∀ᶠ r : ℕ in Filter.atTop, x ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [ev 3,ev (10/k),ev (big p.C p.K),ev (Frame.jumpD p.C p.K),ev p.B,ev p.J]
    with r h3 h10 hbig hjump hb hj
  have h1 : 1 ≤ (r:ℝ) := by linarith only [h3]
  have h0 := Nat.cast_nonneg (α := ℝ) r
  have hl : (r:ℝ) ≤ ((r^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,sq]
    exact le_mul_of_one_le_right h0 h1
  have small (y : ℝ) (hy : y ≤ r) : (r:ℝ)*y ≤ ((r^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_left hy h0
  refine ⟨ht,hk,h0,mul_nonneg (rate_nonneg t k) (sq_nonneg _),
    ?_,(div_le_iff₀' hk).mp (h10.trans hl),hbig.trans hl,hjump.trans hl,
    small _ hb,small _ hj,?_,?_⟩
  · exact_mod_cast h3.trans hl
  · apply cover (a := p.A) (b := p.B) (R := rate t k) h1
    change |p.A| + p.B^2 ≤ |p.A| + |p.H| + p.B^2 + p.J^2
    linarith only [abs_nonneg p.H,sq_nonneg p.J]
  · apply cover (a := p.H) (b := p.J) (R := rate t k) h1
    change |p.H| + p.J^2 ≤ |p.A| + |p.H| + p.B^2 + p.J^2
    linarith only [abs_nonneg p.A,sq_nonneg p.B]

end QD.Queens.Plan
end
end PartSchedule

namespace Cloitre
open OMA.S_oeis_a000170
noncomputable def u (n : ℕ) := Real.log ((a n : ℝ) / (n.factorial : ℝ))
end Cloitre
-- Transfer.lean
section PartTransfer
noncomputable section
namespace QD.Queens.Plan
open Finset Real QD.Queens.Frame Filter OMA.S_oeis_a000170
open scoped Topology

variable {n : ℕ} {p : Plan} {f : Frame n} {t₀ t k τ ε : ℝ}

structure Full (f : Frame n) (t₀ : ℝ) : Prop where
  valid : f.valid
  full : f.T = univ
  size : f.m = n
  bounds : f.bounds t₀

theorem Full.start (h : Full f t₀) (h₀ : 0 < t₀) :
    f.atLevel (exp (4*t₀)) (exp (-(4*t₀))) (exp (-t₀)) 1 := by
  refine atLevel_of_bounds h.valid h.bounds h₀ ?_ zero_lt_one
  intro i _ j _ _
  have hx : commons f.T i j = univ := by ext; simp [h.full]
  rw [h.size,hx,card_univ,Fintype.card_fin,one_mul]

theorem reward_bound (h : 0 ≤ ε) (hs : ε ≤ 1/2) {P W : ℝ}
    (hc : P ≤ ε) (hw : W ≤ τ+ε) : exp (-(τ+5*ε)) ≤ reward W P := by
  have ht : exp (-(2*ε)) ≤ 1-ε := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have j := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*ε)) (show 0 ≤ 1-ε by linarith)
    nlinarith only [j,mul_nonneg h (sub_nonneg.mpr hs)]
  rw [show -(τ+5*ε) = -(τ+ε) + 2*(-(2*ε)) by ring,exp_add,
    show (2:ℝ)*(-(2*ε)) = -(2*ε)+ -(2*ε) by ring,exp_add,←sq]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hw))
    (pow_le_pow_left₀ (exp_pos _).le (ht.trans
      ((sub_le_sub_left hc 1).trans (le_max_left _ _))) 2) (sq_nonneg _) (exp_pos _).le

theorem ratioLower (r : p.Ready) (endgame : p.terminal n τ) (a : f.valid)
    (hl : p.L ≤ f.m) (hs : ε ≤ 1/2)
    (small : p.cost f + p.D/p.L ≤ ε) :
    exp (-(τ+5*ε)) ≤ f.ratio := by
  have hd : 0 ≤ p.D := by unfold D budgetD; positivity
  have hp := div_nonneg hd (Nat.cast_nonneg p.L)
  have hc := cost_nn p f
  refine le_trans (reward_bound ((add_nonneg hc hp).trans small) hs
    (by linarith only [hp,small]) ?_) (lower r endgame a hl)
  unfold bill allowance
  rw [mul_sub,←mul_div_assoc,mul_one]
  linarith only [hc,small,mul_nonneg hd (show 0 ≤ 1/(f.m:ℝ) by positivity)]

end QD.Queens.Plan
end
end PartTransfer

-- Prior
-- Terminal.lean
section PartTerminal
/-! An exact lower transfer for a terminal board with private diagonal labels.
The sole comparison hypothesis is a bound at a negative exponential tilt.
No normalization or rescaling of the weight matrix is assumed in this file. -/
noncomputable section
namespace Terminal
open Real Finset

def tilt {ι : Type} [Fintype ι] (p X : ι → ℝ) (s : ℝ) :=
  ∑ i, p i * exp (s * X i)

variable {m : ℕ}
abbrev MatrixW (m : ℕ) := Fin m → Fin m → ℝ
def wt (P : MatrixW m) (σ : Equiv.Perm (Fin m)) := ∏ i, P i (σ i)
def score (P : MatrixW m) (σ : Equiv.Perm (Fin m)) := ∑ i, P i (σ i)
def perm (P : MatrixW m) := ∑ σ, wt P σ
def supportCount (P : MatrixW m) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin m) // ∀ i, P i (σ i) ≠ 0}

lemma cell {p r : ℝ} (h : p ≤ 1) (f : p = exp r * (1-p)^2) :
    p * exp (2*p) ≤ exp r := by
  have h₁ : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  have h₂ : (1-p)^2 ≤ exp (-(2*p)) := by
    rw [show -(2*p) = -p + -p by ring, exp_add, sq]
    exact mul_self_le_mul_self (sub_nonneg.mpr h) h₁
  calc
    _ ≤ exp r * exp (-(2*p)) * exp (2*p) := by
      exact mul_le_mul_of_nonneg_right (f.le.trans
        (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- At every supported entry of a private state, both diagonal slacks are 1-p.
Use their product to compare each supported permutation to its axis weight. -/
theorem privateBound (P : MatrixW m) (r c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 →
      P i j = exp (r i + c j) * (1-P i j)^2) :
    tilt (wt P) (score P) 2 ≤ (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  classical
  let S := univ.filter (fun σ : Equiv.Perm (Fin m) => ∀ i, P i (σ i) ≠ 0)
  have hc : supportCount P = S.card := by
    unfold supportCount S
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold tilt
  rw [hc, ← nsmul_eq_mul, ← sum_const]
  have he : ∑ σ ∈ S, wt P σ * exp (2*score P σ) =
      ∑ σ, wt P σ * exp (2*score P σ) := by
    refine sum_subset (subset_univ _) ?_
    intro σ _ hn
    simp only [S, mem_filter, mem_univ, true_and, not_forall, not_not] at hn
    obtain ⟨i, hi⟩ := hn
    rw [wt, prod_eq_zero (mem_univ i) hi, zero_mul]
  rw [← he]
  refine sum_le_sum ?_
  intro σ hσ
  have hn := (mem_filter.mp hσ).2
  rw [wt, score, mul_sum, exp_sum, ← prod_mul_distrib,
      ← Equiv.sum_comp σ c, ← sum_add_distrib, exp_sum]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (hp _ _) (exp_pos _).le)
    fun i _ => cell (cap _ _) (privateCell _ _ (hn i))

end Terminal
end
end PartTerminal

-- TerminalCount.lean
section PartTerminalCount
/-! Any matrix supported on an embedded grid of a conflict-free terminal
board yields a lower count. The support may be a strict subset. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n m : ℕ} {f : Frame n} {P : Terminal.MatrixW m}

theorem support_le (hm : f.m = m) (r c : Fin m ↪ Fin n)
    (supports : ∀ i j, P i j ≠ 0 → (r i,c j) ∈ f.T)
    (clear : conflicts f.T = ∅) :
    (Terminal.supportCount P : ℝ) ≤ Queens.count f.T f.m := by
  let S := {σ : Equiv.Perm (Fin m) // ∀ i, P i (σ i) ≠ 0}
  let cell (σ : S) (i : Fin m) : Square n := (r i,c (σ.val i))
  have ok (σ : S) (i : Fin m) : cell σ i ∈ f.T := supports i _ (σ.property i)
  have legal (σ : S) : univ.image (cell σ) ∈ packings f.T f.m := by
    refine mem_packings.mpr ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ok σ i
    · rw [card_image_of_injective _ (fun i j h => r.injective (congrArg Prod.fst h)),
        card_univ,Fintype.card_fin,hm]
    · intro x hx y hy ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have neq : i ≠ j := fun h => ne (congrArg (cell σ) h)
      have hd : ¬(diff (cell σ i) = diff (cell σ j) ∨ plus (cell σ i) = plus (cell σ j)) := by
        intro h
        have bad : (cell σ i,cell σ j) ∈ conflicts f.T :=
          mem_filter.mpr ⟨mem_product.mpr ⟨ok σ i,ok σ j⟩,ne,h⟩
        rw [clear] at bad
        exact notMem_empty _ bad
      exact disjoint_iff.mpr ⟨fun h => neq (r.injective h),
        fun h => neq (σ.val.injective (c.injective h)),not_or.mp hd⟩
  let graph : S → ↥(packings f.T f.m) := fun σ => ⟨_,legal σ⟩
  have inj : Function.Injective graph := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have mem : cell σ i ∈ (graph σ).val := mem_image_of_mem _ (mem_univ i)
    rw [h] at mem
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    have hj : j = i := r.injective (congrArg Prod.fst eq)
    subst j
    exact c.injective (congrArg Prod.snd eq.symm)
  have h := Nat.card_le_card_of_injective graph inj
  rw [Nat.card_eq_fintype_card (α := ↥(packings f.T f.m)),Fintype.card_coe] at h
  exact Nat.cast_le.mpr h

end QD.Queens.Frame
end
end PartTerminalCount

-- TerminalCell.lean
section PartTerminalCell
/-! The two diagonal labels of a surviving cell are private on a
conflict-free board. Balance gives both slack factors exactly. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n}

theorem unique_diag (clear : conflicts f.T = ∅) {x y : Square n}
    (hx : x ∈ f.T) (hy : y ∈ f.T)
    (hd : diff x = diff y ∨ plus x = plus y) : x = y := by
  by_contra hne
  have hit : (x,y) ∈ conflicts f.T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hne,hd⟩
  rw [clear] at hit
  exact notMem_empty _ hit

theorem private_slack (A : f.valid) (clear : conflicts f.T = ∅)
    (x : Square n) (hx : x ∈ f.T) (d : Fin (2*n-1) ⊕ Fin (2*n-1))
    (hd : Sum.inr d ∈ labels x) :
    exp (f.z (.inr d)) = 1 - f.P (labels x) := by
  obtain ⟨_,_,_,_,M⟩ := A
  have ha : Sum.inr d ∈ (rows f.R ∪ cols f.U)ᶜ := by
    simp [rows,cols,rowTag,colTag]
  have hs : star (support f.T) (.inr d) = {labels x} := by
    ext b
    rw [star, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb,hi⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have he : x = y := by
        apply unique_diag clear hx hy
        cases d with
        | inl a =>
          simp [labels] at hd hi
          exact Or.inl (hd.symm.trans hi)
        | inr a =>
          simp [labels] at hd hi
          exact Or.inr (hd.symm.trans hi)
      rw [he]
    · rintro rfl
      exact ⟨mem_image_of_mem _ hx,hd⟩
  have h := Margins.bal M (.inr d)
  rw [load,hs,sum_singleton,(Margins.diag M (.inr d) ha).2] at h
  linarith only [h]

theorem cell (A : f.valid) (clear : conflicts f.T = ∅) (x : Square n) (hx : x ∈ f.T) :
    0 ≤ f.P (labels x) ∧ f.P (labels x) ≤ 1 ∧
    f.P (labels x) =
      exp (f.z (rowTag x.1) + f.z (colTag x.2)) * (1-f.P (labels x))^2 := by
  have d₁ := private_slack A clear x hx (.inl (diff x)) (by simp [labels])
  have d₂ := private_slack A clear x hx (.inr (plus x)) (by simp [labels])
  obtain ⟨_,_,_,_,M⟩ := A
  have hp := Margins.logs M x hx
  refine ⟨(exp_pos _).le.trans_eq hp.symm, by linarith only [d₁,exp_pos (f.z (.inr (.inl (diff x))))],?_⟩
  apply hp.trans
  have he : along f.z (labels x) =
      (f.z (rowTag x.1) + f.z (colTag x.2)) +
      (f.z (.inr (.inl (diff x))) + f.z (.inr (.inr (plus x)))) := by
    simp [along,labels,rowTag,colTag]
    ring
  rw [he,exp_add,exp_add (f.z (.inr (.inl (diff x)))),d₁,d₂,sq]

end QD.Queens.Frame
end
end PartTerminalCell

-- Endgame.lean
section PartEndgame
noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} (f : Frame n)

def entries (r c : Fin f.m ↪ Fin n) : MatrixW f.m :=
  fun i j => if (r i,c j) ∈ f.T then f.P (labels (r i,c j)) else 0

def axes (r c : Fin f.m ↪ Fin n) : ℝ :=
  (∑ i, f.z (rowTag (r i))) + ∑ j, f.z (colTag (c j))

end QD.Queens.Frame
end
end PartEndgame

-- Grid.lean
section PartGrid
/-! The active axes give a square grid of fitted entries, with zeros
off support. No assumption on diagonal conflicts is necessary. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n}

theorem grid (A : f.valid) :
    ∃ r c : Fin f.m ↪ Fin n, (univ.image r = f.R) ∧ (univ.image c = f.U) ∧
      (∀ i, ∑ j, f.entries r c i j = 1) ∧ (∀ j, ∑ i, f.entries r c i j = 1) := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have K := core a.mask f.P
  have sz := (axisCards a.regular.toParent K (fun _ => rfl)).2
  rw [colsCard] at sz
  have hu : f.U.card = f.m := by unfold m; exact_mod_cast sz
  let r : Fin f.m ↪ Fin n := (f.R.orderEmbOfFin (show f.R.card = f.m from rfl)).toEmbedding
  let c : Fin f.m ↪ Fin n := (f.U.orderEmbOfFin hu).toEmbedding
  have hr : univ.image r = f.R := image_orderEmbOfFin_univ f.R rfl
  have hc : univ.image c = f.U := image_orderEmbOfFin_univ f.U hu
  obtain ⟨_,row,col⟩ := axisMass _ _ _ _ _ _ _ _ _ a.regular.toParent K (fun _ => rfl)
  refine ⟨r,c,hr,hc,?_,?_⟩
  · intro i
    have mem : r i ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ i)
    have h := row (rowTag (r i)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (colTag (n:=n)) := by intro x y he; simpa [colTag] using he
    rw [cols,←hc,sum_image inj.injOn,sum_image c.injective.injOn] at h
    exact h
  · intro j
    have mem : c j ∈ f.U := hc ▸ mem_image_of_mem c (mem_univ j)
    have h := col (colTag (c j)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (rowTag (n:=n)) := by intro x y he; simpa [rowTag] using he
    rw [rows,←hr,sum_image inj.injOn,sum_image r.injective.injOn] at h
    exact h

end QD.Queens.Frame
end
end PartGrid

-- Residual.lean
section PartResidual
/-! Row Gram matrix and the centered right-hand side for a bounded
doubly stochastic matrix on the terminal support. -/

noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def gramRows (P : MatrixW m) (i k : Fin m) : ℝ := ∑ j, P i j * P k j

def marg (P : MatrixW m) (i : Fin m) : ℝ := ∑ j, P i j * (2 * P i j)

def rhs (P : MatrixW m) (i : Fin m) : ℝ :=
  marg P i - ∑ j, P i j * marg (fun a b => P b a) j

theorem residual (P : MatrixW m) (h : ℝ) (hh : 0 ≤ h)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1) :
    (∀ i, ∑ j, gramRows P i j = 1) ∧ (∀ j, ∑ i, gramRows P i j = 1) ∧
    (∑ i, rhs P i = 0) ∧ (∀ i, |rhs P i| ≤ 2*h) ∧
    (∀ j, 0 ≤ marg (fun a b => P b a) j ∧ marg (fun a b => P b a) j ≤ 2*h) := by
  have avg (u v : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (mass : ∑ j, u j = 1)
      (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 2*h) :
      0 ≤ ∑ j, u j * v j ∧ ∑ j, u j * v j ≤ 2*h := by
    refine ⟨sum_nonneg (fun j _ => mul_nonneg (hu j) (hv j).1),?_⟩
    calc
      _ ≤ ∑ j, u j * (2*h) := by
        apply sum_le_sum
        intro j _
        rw [mul_comm (u j),mul_comm (u j)]
        exact mul_le_mul (hv j).2 le_rfl (hu j) (by positivity)
      _ = 2*h := by rw [← sum_mul,mass,one_mul]
  have entry (i j : Fin m) : 0 ≤ 2*P i j ∧ 2*P i j ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (nn i j),mul_le_mul_of_nonneg_left (cap i j) (by norm_num)⟩
  have cm (j : Fin m) : 0 ≤ marg (fun a b => P b a) j ∧
      marg (fun a b => P b a) j ≤ 2*h :=
    avg (fun i => P i j) (fun i => 2 * P i j) (fun i => nn i j) (col j) (fun i => entry i j)
  refine ⟨?_,?_,?_,?_,cm⟩
  · intro i
    unfold gramRows
    rw [sum_comm]
    simp only [← mul_sum,col,mul_one,row]
  · intro j
    unfold gramRows
    rw [sum_comm]
    simp only [← sum_mul,col,one_mul,row]
  · unfold rhs
    rw [sum_sub_distrib,sum_comm (f := fun i j => P i j * marg (fun a b => P b a) j)]
    simp only [← sum_mul,col,one_mul]
    unfold marg
    rw [sum_comm,sub_self]
  · intro i
    have hu := avg (P i) (fun j => 2 * P i j) (nn i) (row i) (entry i)
    have hv := avg (P i) (marg (fun a b => P b a)) (nn i) (row i) cm
    rw [rhs,abs_le]
    change 0 ≤ marg P i ∧ marg P i ≤ 2*h at hu
    constructor <;> linarith only [hu,hv]

end Terminal
end
end PartResidual

-- GramBound.lean
section PartGramBound
/-! Any active-row and active-column enumeration carries the ordinary
common-column hypothesis to a positive minorization of the row Gram
kernel. Private diagonals are unnecessary for this estimate. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem gramBound (A : f.atLevel C c δ k) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (i j : Fin f.m) :
    k*c^2/f.m ≤ gramRows (f.entries r u) i j := by
  have hr' (a : Fin f.m) : r a ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ a)
  change Margins f.T f.R f.U f.P f.s f.z C c δ k at A
  obtain ⟨V,hV,sz,pairs⟩ := A.pairs _ (hr' i) _ (hr' j)
  have size : k*(f.m:ℝ) ≤ (V.card:ℝ) := sz
  have hm : 0 < (f.m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hc : 0 < c := A.lo
  let w (a : Fin f.m) (y : Fin n) :=
    if (r a,y) ∈ f.T then f.P (labels (r a,y)) else 0
  have pos (a : Fin f.m) (y : Fin n) : 0 ≤ w a y := by
    unfold w
    split
    next h => rw [A.logs _ h]; exact (exp_pos _).le
    · exact le_rfl
  have low (a : Fin f.m) (y : Fin n) (hy : (r a,y) ∈ f.T) :
      c/f.m ≤ w a y := by
    rw [show w a y = f.P (labels (r a,y)) from if_pos hy]
    exact (A.weights _ hy).1
  calc
    _ = k*(f.m:ℝ) * ((c/f.m)*(c/f.m)) := by field_simp
    _ ≤ (V.card:ℝ) * ((c/f.m)*(c/f.m)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ _y ∈ V, (c/f.m)*(c/f.m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ V, w i y * w j y := by
      apply sum_le_sum
      intro y hy
      exact mul_le_mul (low i y (pairs y hy).1) (low j y (pairs y hy).2)
        (by positivity) (pos i y)
    _ ≤ ∑ y ∈ f.U, w i y * w j y :=
      sum_le_sum_of_subset_of_nonneg hV fun y _ _ => mul_nonneg (pos i y) (pos j y)
    _ = _ := by rw [←hu,sum_image u.injective.injOn]; rfl

end QD.Queens.Frame
end
end PartGramBound

-- Minorant.lean
section PartMinorant
/-! A linear lower estimate of the positively tilted permanent after splitting
the exponent across row and column potentials. -/
noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def minor (P : MatrixW m) (a b : Fin m → ℝ) (i j : Fin m) : ℝ :=
  P i j * (1 + (2 * P i j - a i - b j))

def squares (P : MatrixW m) : ℝ := ∑ i, ∑ j, (P i j)^2

/-- Only the total mass of the potentials and nonnegativity of the
linear minorant are needed for this comparison. -/
theorem minorant (P : MatrixW m) (a b r c : Fin m → ℝ)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 → P i j = exp (r i + c j) * (1-P i j)^2)
    (pos : ∀ i j, 0 ≤ minor P a b i j)
    (mass : (∑ i, a i) + (∑ j, b j) = 2*squares P) :
    exp (2*squares P) * perm (minor P a b) ≤
      (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  apply le_trans _ (privateBound P r c nn cap privateCell)
  rw [perm, mul_sum, tilt]
  refine sum_le_sum fun σ _ => ?_
  have h : wt (minor P a b) σ ≤ ∏ i, (P i (σ i) * exp (2*P i (σ i) - a i - b (σ i))) := by
    refine prod_le_prod₀ (fun i _ => pos i (σ i)) (fun i _ => ?_)
    unfold minor
    exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (nn i (σ i))
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [prod_mul_distrib, ← exp_sum]
  have hs : ∑ i, (2 * P i (σ i) - a i - b (σ i)) = 2 * score P σ - 2*squares P := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, Equiv.sum_comp σ b, score]
    linarith only [mass]
  rw [hs, mul_left_comm, ← exp_add,
      show 2*squares P + (2*score P σ - 2*squares P) = 2*score P σ by ring, wt]

end Terminal
end
end PartMinorant

-- Poisson.lean
section PartPoisson
/-! A finite Poisson equation for a doubly stochastic kernel with
a strictly positive lower bound. The correction by the unnormalized
sum makes the operator invertible without selecting a pivot coordinate. -/

noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

private def augmented (K : MatrixW m) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x i - (∑ j, K i j * x j) + ∑ j, x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    have H : (∑ j, K i j * (c*x j)) = c * ∑ j, K i j * x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,H,←mul_sum]
    ring

private lemma augTotal (K : MatrixW m) (col : ∀ j, ∑ i, K i j = 1) (x : Fin m → ℝ) :
    ∑ i, augmented K x i = (m:ℝ) * ∑ i, x i := by
  have H : (∑ i, ∑ j, K i j * x j) = ∑ j, x j := by
    rw [sum_comm]
    simp only [←sum_mul,col,one_mul]
  change (∑ i, (x i - (∑ j, K i j * x j) + ∑ j, x j)) = _
  rw [sum_add_distrib,sum_sub_distrib,H,sub_self,zero_add,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma augBound (K : MatrixW m) (x : Fin m → ℝ) (q b : ℝ)
    (hq : 0 < q) (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, augmented K x i = 0)
    (bound : ∀ i, |augmented K x i| ≤ b) (i : Fin m) :
    |x i| ≤ b / (m * q) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hz : ∑ j, x j = 0 :=
    (mul_eq_zero.mp ((augTotal K col x).symm.trans hf)).resolve_left hm.ne'
  obtain ⟨k,_,maxi⟩ := exists_max_image (univ : Finset (Fin m)) (fun j => |x j|)
    ⟨i,mem_univ i⟩
  have E : (∑ j, K k j * x j) = ∑ j, (K k j - q)*x j := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,hz,mul_zero,sub_zero]
  have F : |∑ j, K k j * x j| ≤ (1-(m:ℝ)*q)*|x k| := by
    rw [E]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, (K k j - q)*|x k| := by
        apply sum_le_sum
        intro j hj
        have h := sub_nonneg.mpr (mix k j)
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (maxi j hj) h
      _ = _ := by
        rw [←sum_mul,sum_sub_distrib,row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have G : |x k - ∑ j, K k j * x j| ≤ b := by
    have H := bound k
    change |x k - (∑ j, K k j * x j) + ∑ j, x j| ≤ b at H
    rwa [hz,add_zero] at H
  have B := abs_sub_le (x k) (∑ j, K k j * x j) 0
  rw [sub_zero,sub_zero] at B
  exact (maxi i (mem_univ i)).trans ((le_div_iff₀ (mul_pos hm hq)).mpr (by
    linarith only [B,F,G]))

/-- The selected solution is centred, even though the equation alone
is invariant under adding a constant. -/
theorem poissonCentered (K : MatrixW m) (f : Fin m → ℝ) (q b : ℝ)
    (hq : 0 < q) (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, f i = 0) (bound : ∀ i, |f i| ≤ b) :
    ∃ a : Fin m → ℝ, (∑ i, a i) = 0 ∧
      (∀ i, a i - ∑ j, K i j * a j = f i) ∧ ∀ i, |a i| ≤ b / (m * q) := by
  have inj : Function.Injective (augmented K) := by
    intro x y he
    have hz : augmented K (x-y) = 0 := by rw [map_sub,he,sub_self]
    have h := augBound K (x-y) q 0 hq row col mix (by simp [hz]) (by simp [hz])
    funext i
    have hi := h i
    rw [zero_div,Pi.sub_apply,abs_nonpos_iff,sub_eq_zero] at hi
    exact hi
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj f
  have hs : ∑ i, augmented K a i = 0 := by rw [ha,hf]
  have zero : ∑ j, a j = 0 := by
    by_cases hm : m = 0
    · subst m
      simp
    · exact (mul_eq_zero.mp ((augTotal K col a).symm.trans hs)).resolve_left
        (Nat.cast_ne_zero.mpr hm)
  refine ⟨a,zero,?_,augBound K a q b hq row col mix hs (by rw [ha]; exact bound)⟩
  intro i
  have hi := congrFun ha i
  change a i - (∑ j, K i j * a j) + ∑ j, a j = f i at hi
  rwa [zero,add_zero] at hi

theorem poisson (K : MatrixW m) (f : Fin m → ℝ) (q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, f i = 0) (bound : ∀ i, |f i| ≤ b) :
    ∃ a : Fin m → ℝ, (∀ i, a i - ∑ j, K i j * a j = f i) ∧ ∀ i, |a i| ≤ b / (m * q) := by
  obtain ⟨a,_,eq,est⟩ := poissonCentered K f q b hq row col mix hf bound
  refine ⟨a,eq,fun i => ?_⟩
  by_cases h : a i = 0
  · rw [h,abs_zero]
    positivity
  · exact est i

end Terminal
end
end PartPoisson

-- LinearFinish.lean
section PartLinearFinish
/-! A one-sided replacement for a second fit or a negative tilt.
The permanent lower estimate on a doubly stochastic matrix is still needed. -/
noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def deviation (h q : ℝ) (m : ℕ) := 4*h+2*(2*h/(m*q))

structure Near (P U : MatrixW m) (d : ℝ) : Prop where
  row : ∀ i, ∑ j, U i j = 1
  col : ∀ j, ∑ i, U i j = 1
  bounds : ∀ i j, (1-d)*P i j ≤ U i j ∧ U i j ≤ (1+d)*P i j
  nn : ∀ i j, 0 ≤ U i j

theorem constructNear (P : MatrixW m) (h q : ℝ) (hh : 0 ≤ h) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (mix : ∀ i j, q ≤ gramRows P i j) (small : deviation h q m ≤ 1) :
    ∃ a b : Fin m → ℝ, Near P (minor P a b) (deviation h q m) ∧
      (∑ i, a i) + (∑ j, b j) = 2*squares P := by
  obtain ⟨kr,kc,sf,bf,bc⟩ := residual P h hh nn cap row col
  obtain ⟨a,ha,ba⟩ := poisson (gramRows P) (rhs P) q (2*h) hq (by positivity) kr kc mix sf bf
  let c := marg (fun i j => P j i)
  let b := fun j => c j - ∑ i, P i j * a i
  have act (i) : ∑ k, gramRows P i k * a k = ∑ j, P i j * ∑ k, P k j * a k := by
    simp only [gramRows, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have front (i) : a i + ∑ j, P i j * b j = marg P i := by
    have H := ha i
    rw [act, rhs] at H
    simp only [b, c, mul_sub, sum_sub_distrib]
    linarith only [H]
  have rowU (i) : ∑ j, minor P a b i j = 1 := by
    have H := front i
    unfold marg at H
    simp only [minor, mul_add, mul_one, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, row, one_mul]
    linarith only [H]
  have colU (j) : ∑ i, minor P a b i j = 1 := by
    have H : b j = (∑ i, P i j * (2 * P i j)) - ∑ i, P i j * a i := rfl
    simp only [minor, mul_add, mul_one, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, col, one_mul]
    linarith only [H]
  have bounds (i j) : (1-deviation h q m)*P i j ≤ minor P a b i j ∧
      minor P a b i j ≤ (1+deviation h q m)*P i j := by
    let M := 2*h/(m*q)
    have H : |∑ k, P k j * a k| ≤ M := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ k, P k j * M := sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (nn k j)]
          exact mul_le_mul_of_nonneg_left (ba k) (nn k j)
        _ = M := by rw [← sum_mul, col, one_mul]
    have cb : 0 ≤ c j ∧ c j ≤ 2*h := bc j
    have A : -M ≤ a i ∧ a i ≤ M := abs_le.mp (ba i)
    have E := abs_le.mp H
    rw [minor, mul_comm (P i j)]
    constructor
    · apply mul_le_mul_of_nonneg_right _ (nn i j)
      change 1-(4*h+2*M) ≤ 1+(2*P i j - a i - (c j - ∑ k, P k j * a k))
      linarith only [A.2,cb.2,E.1,nn i j,hh]
    · apply mul_le_mul_of_nonneg_right _ (nn i j)
      change 1+(2*P i j - a i - (c j - ∑ k, P k j * a k)) ≤ 1+(4*h+2*M)
      linarith only [A.1,cb.1,E.2,cap i j,hh]
  refine ⟨a,b,⟨rowU,colU,bounds,fun i j =>
    (mul_nonneg (sub_nonneg.mpr small) (nn i j)).trans (bounds i j).1⟩,?_⟩
  have G := congrArg (fun v : Fin m → ℝ => ∑ i, v i) (funext front)
  change ∑ i, (a i + ∑ j, P i j * b j) = ∑ i, marg P i at G
  rw [sum_add_distrib, sum_comm (f := fun i j => P i j * b j)] at G
  simp only [← sum_mul, col, one_mul] at G
  rw [G, squares, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [marg, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- This conclusion refers to the original support. No tilted matrix
permanent or second nonlinear balancing estimate is an input. -/
theorem linearFinish (P : MatrixW m) (h q : ℝ) (hh : 0 ≤ h) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (mix : ∀ i j, q ≤ gramRows P i j) (small : deviation h q m ≤ 1)
    (r c : Fin m → ℝ) (one : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 → P i j = exp (r i + c j) * (1-P i j)^2) :
    ∃ U, Near P U (deviation h q m) ∧
      exp (2*squares P) * perm U ≤ (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  obtain ⟨a,b,H,M⟩ := constructNear P h q hh hq nn cap row col mix small
  exact ⟨_,H,minorant P a b r c nn one privateCell H.nn M⟩

end Terminal
end
end PartLinearFinish

-- ViaLinear.lean
section PartViaLinear
/-! A direct route to the terminal estimate through a doubly stochastic
minorant. The last inequality in BaseEstimate remains a hypothesis. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k τ : ℝ}

def allowanceCoeff (C c k : ℝ) := 4*C + 4*C/(k*c^2)

def BaseEstimate (f : Frame n) (C c k τ : ℝ) : Prop :=
  ∀ r u : Fin f.m ↪ Fin n, univ.image r = f.R → univ.image u = f.U →
    ∀ U, Near (f.entries r u) U (allowanceCoeff C c k/f.m) →
      exp (-τ) * exp f.fit * exp (f.axes r u) ≤ exp (2*squares (f.entries r u)) * perm U

theorem privateMatrix (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (large : allowanceCoeff C c k ≤ f.m) :
    ∃ (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m),
      univ.image r = f.R ∧ univ.image u = f.U ∧
      Near (f.entries r u) U (allowanceCoeff C c k/f.m) ∧
      exp (2*squares (f.entries r u)) * perm U ≤ Queens.count f.T f.m * exp (f.axes r u) := by
  have F : f.valid := ⟨_,_,_,_,A⟩
  have hc := Margins.lo A
  have hk := Margins.overlap A
  have hC := Margins.caps A
  have hm : 0 < (f.m:ℝ) := by
    exact_mod_cast (show 0 < f.m by have : 2 ≤ f.m := Margins.size A; omega)
  obtain ⟨r,u,hr,hu,row,col⟩ := grid F
  have supp (i j) (h : f.entries r u i j ≠ 0) : (r i,u j) ∈ f.T := by
    by_contra hn
    simp [entries,hn] at h
  have fitcell (i j) : 0 ≤ f.entries r u i j ∧ f.entries r u i j ≤ 1 ∧
      (f.entries r u i j ≠ 0 → f.entries r u i j =
      exp (f.z (rowTag (r i))+f.z (colTag (u j))) * (1-f.entries r u i j)^2) := by
    by_cases h : (r i,u j) ∈ f.T
    · obtain ⟨nn,le,eq⟩ := cell F clear _ h
      rw [entries,if_pos h]
      exact ⟨nn,le,fun _ => eq⟩
    · simp [entries,h]
  have hs : 0 ≤ C/f.m := div_nonneg (by linarith only [hC]) hm.le
  have bound (i j) : f.entries r u i j ≤ C/f.m := by
    by_cases h : (r i,u j) ∈ f.T
    · rw [entries,if_pos h]
      exact (Margins.weights A _ h).2
    · simpa only [entries,if_neg h] using hs
  have coef : deviation (C/f.m) (k*c^2/f.m) f.m = allowanceCoeff C c k/f.m := by
    unfold deviation allowanceCoeff
    field_simp
    ring
  have small := (div_le_one hm).mpr large
  rw [← coef] at small
  obtain ⟨U,near,low⟩ := linearFinish (f.entries r u) _ _ hs (by positivity : 0 < k*c^2/f.m)
    (fun i j => (fitcell i j).1) bound row col (gramBound A r u hr hu) small
    (fun i => f.z (rowTag (r i))) (fun j => f.z (colTag (u j)))
    (fun i j => (fitcell i j).2.1) (fun i j => (fitcell i j).2.2)
  rw [coef] at near
  exact ⟨r,u,U,hr,hu,near,low.trans (mul_le_mul_of_nonneg_right
    (support_le (f:=f) rfl r u supp clear) (exp_pos (f.axes r u)).le)⟩

theorem BaseEstimate.bound (H : f.BaseEstimate C c k τ) (A : f.atLevel C c δ k)
    (clear : conflicts f.T = ∅) (large : allowanceCoeff C c k ≤ f.m) :
    exp (-τ) ≤ f.ratio := by
  obtain ⟨r,u,U,hr,hu,near,low⟩ := privateMatrix A clear large
  apply (le_div_iff₀ (exp_pos f.fit)).mpr
  exact le_of_mul_le_mul_right ((H r u hr hu U near).trans low) (exp_pos (f.axes r u))
end QD.Queens.Frame

end
end PartViaLinear

-- Quadratic.lean
section PartQuadratic
/-! Quadratic correction on missing row and column sets.
Only finite algebra and magnitude bounds are addressed here. -/

noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

structure Coeff (m : ℕ) where
  a : Fin m → ℝ
  b : Fin m → ℝ
  X : MatrixW m
  Y : MatrixW m
  Z : MatrixW m

def flip (P : MatrixW m) : MatrixW m := fun i j => P j i
def Coeff.swap (A : Coeff m) : Coeff m := ⟨A.b,A.a,flip A.X,A.Z,A.Y⟩

/-- Linear equations in one orientation. A second instance on the transpose
gives the column equations. The two constant offsets cancel at equal depth. -/
structure RowLaws (P : MatrixW m) (A : Coeff m) : Prop where
  row : ∀ i, ∑ j, P i j = 1
  affine : ∀ i, A.a i + (∑ j, P i j * A.b j) + (∑ j, P i j * A.X i j) = 0
  left : ∀ i k, (∑ j, P i j * A.X k j) - A.Y i k = 1/(2*(m:ℝ))
  right : ∀ i l, A.X i l - (∑ j, P i j * A.Z j l) = P i l - 1/(2*(m:ℝ))
  symY : ∀ i k, A.Y i k = A.Y k i
  symZ : ∀ j l, A.Z j l = A.Z l j

def pairs (M : MatrixW m) (I : Finset (Fin m)) :=
  (∑ i ∈ I, ∑ k ∈ I, if i = k then 0 else M i k) / 2

def g (A : Coeff m) (I J : Finset (Fin m)) :=
  (∑ i ∈ I, A.a i) + (∑ j ∈ J, A.b j) + (∑ i ∈ I, ∑ j ∈ J, A.X i j)
  - pairs A.Y I - pairs A.Z J

def F (A : Coeff m) (I J : Finset (Fin m)) := 1 + g A I J

def H (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :=
  A.a i + A.b j + A.X i j + (∑ k ∈ I, (A.X k j - A.Y i k)) +
  (∑ l ∈ J, (A.X i l - A.Z j l))

variable {P : MatrixW m} {A : Coeff m} {I J : Finset (Fin m)}
  {i j : Fin m}

lemma pairStep (M : MatrixW m) (sym : ∀ a b, M a b = M b a) (hi : i ∉ I) :
    pairs M (insert i I) = pairs M I + ∑ k ∈ I, M i k := by
  have off (k : Fin m) (hk : k ∈ I) : i ≠ k := fun he => hi (he ▸ hk)
  have fwd : ∑ k ∈ I, (if i = k then 0 else M i k) = ∑ k ∈ I, M i k :=
    sum_congr rfl fun k hk => if_neg (off k hk)
  have rev : ∑ k ∈ I, (if k = i then 0 else M k i) = ∑ k ∈ I, M i k :=
    sum_congr rfl fun k hk => (if_neg (off k hk).symm).trans (sym k i)
  simp only [pairs,sum_insert hi,if_true,sum_add_distrib,fwd,rev]
  ring

theorem RowLaws.step (L : RowLaws P A) (hi : i ∉ I) (hj : j ∉ J) :
    g A (insert i I) (insert j J) = g A I J + H A I J i j := by
  unfold g H
  rw [pairStep A.Y L.symY hi,pairStep A.Z L.symZ hj]
  simp only [sum_insert hi,sum_insert hj,sum_add_distrib,sum_sub_distrib]
  ring

theorem RowLaws.cancellation (L : RowLaws P A) (eq : I.card = J.card) (i : Fin m) :
    ∑ j, P i j * H A I J i j = ∑ l ∈ J, P i l := by
  have left (k : Fin m) : ∑ j, P i j * (A.X k j - A.Y i k) = 1/(2*(m:ℝ)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,L.row,one_mul,L.left]
  have right (l : Fin m) :
      ∑ j, P i j * (A.X i l - A.Z j l) = P i l - 1/(2*(m:ℝ)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,L.row,one_mul,L.right]
  simp only [H,mul_add,sum_add_distrib,←sum_mul,L.row,one_mul,L.affine,mul_sum]
  rw [sum_comm (f:=fun j k => P i j * (A.X k j - A.Y i k)),
      sum_comm (f:=fun j l => P i j * (A.X i l - A.Z j l))]
  simp only [left,right,sum_sub_distrib,sum_const,eq]
  ring

theorem RowLaws.residual (L : RowLaws P A) (eq : I.card = J.card) (hi : i ∉ I) :
    (∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J)) - F A I J =
      -∑ j ∈ J, P i j * (g A I J + H A I J i j) := by
  let v (j) := P i j * (1 + (g A I J + H A I J i j))
  have allv : ∑ j, v j = F A I J + ∑ j ∈ J, P i j := by
    simp only [v,mul_add,mul_one,sum_add_distrib,←sum_mul,L.row,one_mul,L.cancellation eq,F,add_assoc]
  have first : ∑ j ∈ J, v j = (∑ j ∈ J, P i j) +
      (∑ j ∈ J, P i j * (g A I J + H A I J i j)) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp [v,mul_add]
  have last : ∑ j ∈ Jᶜ, v j = ∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J) := by
    exact sum_congr rfl fun j hj => by rw [F,L.step hi (mem_compl.mp hj)]
  have e := sum_add_sum_compl J v
  rw [first,last,allv] at e
  linarith only [e]

lemma swap_g (A : Coeff m) (I J : Finset (Fin m)) : g A.swap J I = g A I J := by
  simp only [g,Coeff.swap,flip]
  rw [sum_comm (f:=fun j i => A.X i j)]
  ring

lemma swap_H (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :
    H A.swap J I j i = H A I J i j := by
  simp only [H,Coeff.swap,flip]
  ring

theorem colCancellation (L : RowLaws (flip P) A.swap) (eq : I.card = J.card) (j : Fin m) :
    ∑ i, P i j * H A I J i j = ∑ k ∈ I, P k j := by
  simpa only [flip,swap_H] using L.cancellation eq.symm j

theorem colResidual (L : RowLaws (flip P) A.swap) (eq : I.card = J.card) (hj : j ∉ J) :
    (∑ i ∈ Iᶜ, P i j * F A (insert i I) (insert j J)) - F A I J =
      -∑ i ∈ I, P i j * (g A I J + H A I J i j) := by
  simpa only [F,flip,swap_g,swap_H] using L.residual eq.symm hj

structure Caps (A : Coeff m) (h : ℝ) : Prop where
  nn : 0 ≤ h
  a : ∀ i, |A.a i| ≤ h
  b : ∀ j, |A.b j| ≤ h
  X : ∀ i j, |A.X i j| ≤ h
  Y : ∀ i k, |A.Y i k| ≤ h
  Z : ∀ j l, |A.Z j l| ≤ h

variable {h u : ℝ}

lemma sumBound (S : Finset (Fin m)) (v : Fin m → ℝ) {z : ℝ} (hv : ∀ i, |v i| ≤ z) :
    |∑ i ∈ S, v i| ≤ S.card * z := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=S) (fun i _ => hv i)

lemma pairsBound (M : MatrixW m) (S : Finset (Fin m))
    (nn : 0 ≤ h) (cap : ∀ i j, |M i j| ≤ h) :
    |pairs M S| ≤ S.card * (S.card*h) / 2 := by
  rw [pairs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sumBound
  intro i
  apply sumBound
  intro j
  split
  · simpa only [abs_zero] using nn
  · exact cap i j

theorem Caps.g_bound (B : Caps A h) (eq : I.card = J.card) :
    |g A I J| ≤ 2*(J.card:ℝ)*(J.card+1)*h := by
  have x := sumBound I (fun i => ∑ j ∈ J, A.X i j) (fun i => sumBound J _ (B.X i))
  have a := sumBound I _ B.a
  have b := sumBound J _ B.b
  have y := pairsBound _ I B.nn B.Y
  have z := pairsBound _ J B.nn B.Z
  rw [eq] at x a y
  unfold g
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add a b)) x)) y)) z) |>.trans ?_
  exact le_of_eq (by ring)

theorem Caps.H_bound (B : Caps A h) (eq : I.card = J.card) (i j : Fin m) :
    |H A I J i j| ≤ (3+4*(J.card:ℝ))*h := by
  have x := sumBound I (fun k => A.X k j - A.Y i k) (fun k =>
    (abs_sub _ _).trans (add_le_add (B.X k j) (B.Y i k)))
  have y := sumBound J (fun l => A.X i l - A.Z j l) (fun l =>
    (abs_sub _ _).trans (add_le_add (B.X i l) (B.Z j l)))
  rw [eq] at x
  have z := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (B.a i) (B.b j))) (B.X i j))
  unfold H
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add z x)) y)).trans ?_
  exact le_of_eq (by ring)

/-- Taking both caps of order 1/m gives the required cubic depth error. -/
theorem RowLaws.error (L : RowLaws P A) (B : Caps A h) (cap : ∀ i j, |P i j| ≤ u)
    (eq : I.card = J.card) (hi : i ∉ I) :
    |(∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J)) - F A I J| ≤
      J.card * (u * (2*(J.card:ℝ)*(J.card+1)*h + (3+4*(J.card:ℝ))*h)) := by
  rw [L.residual eq hi,abs_neg]
  apply sumBound
  intro j
  rw [abs_mul]
  exact mul_le_mul (cap i j)
    ((abs_add_le _ _).trans (add_le_add (B.g_bound eq) (B.H_bound eq i j)))
    (abs_nonneg _) ((abs_nonneg _).trans (cap i j))

theorem colError (L : RowLaws (flip P) A.swap) (B : Caps A h) (cap : ∀ i j, |P i j| ≤ u)
    (eq : I.card = J.card) (hj : j ∉ J) :
    |(∑ i ∈ Iᶜ, P i j * F A (insert i I) (insert j J)) - F A I J| ≤
      I.card * (u * (2*(I.card:ℝ)*(I.card+1)*h + (3+4*(I.card:ℝ))*h)) := by
  have D : Caps A.swap h := ⟨B.nn,B.b,B.a,fun i j => B.X j i,B.Z,B.Y⟩
  have p : ∀ j i, |flip P j i| ≤ u := fun j i => cap i j
  simpa only [F,flip,swap_g] using L.error D p eq.symm hj

end Cofactor
end
end PartQuadratic

-- Axis.lean
section PartAxis
/-! Compact active-axis form of the shifted matrix. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

def axisOff (U : MatrixW m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => 1/(2*(m:ℝ)))
    (Matrix.of fun i j => U i j - 1/(2*(m:ℝ)))
    (Matrix.of fun i j => U j i - 1/(2*(m:ℝ)))
    (Matrix.of fun _ _ => 1/(2*(m:ℝ)))

def centered (U : MatrixW m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => U i j - 1/(m:ℝ)

end Terminal
end
end PartAxis

-- Envelope.lean
section PartEnvelope
/-! Uniform hypotheses on the doubly stochastic minorant. -/

noncomputable section
namespace Terminal
open Finset

structure Dense {m : ℕ} (U : MatrixW m) (H q : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ U i j
  cap : ∀ i j, U i j ≤ H/m
  row : ∀ i, ∑ j, U i j = 1
  col : ∀ j, ∑ i, U i j = 1
  mix : ∀ i j, q/m ≤ gramRows U i j

end Terminal

namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem dense (A : f.atLevel C c δ k) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : Terminal.MatrixW f.m)
    (N : Terminal.Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (small : allowanceCoeff C c k/f.m ≤ 1/2) : Terminal.Dense U (2*C) (k*c^2/4) := by
  have B := Margins.regular A
  have cap (i j) : 0 ≤ f.entries r u i j ∧ f.entries r u i j ≤ C/f.m := by
    unfold entries
    split
    next h => exact B.weights _ (mem_image_of_mem _ h)
    · exact ⟨le_rfl,div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)⟩
  have half (i j) : 1/2 * f.entries r u i j ≤ U i j :=
    (mul_le_mul_of_nonneg_right (by linarith only [small] :
      (1:ℝ)/2 ≤ 1 - allowanceCoeff C c k/f.m) (cap i j).1).trans (N.bounds i j).1
  refine ⟨N.nn,?_,N.row,N.col,?_⟩
  · intro i j
    rw [mul_div_assoc]
    exact (N.bounds i j).2.trans (mul_le_mul (by linarith only [small]) (cap i j).2
      (cap i j).1 (by norm_num))
  · intro i j
    calc
      _ = (1/4:ℝ) * (k*c^2/f.m) := by ring
      _ ≤ (1/4:ℝ) * gramRows (f.entries r u) i j :=
        mul_le_mul_of_nonneg_left (gramBound A r u hr hu i j) (by norm_num)
      _ ≤ gramRows U i j := by
        rw [gramRows,gramRows,mul_sum]
        apply sum_le_sum
        intro a _
        have hh := mul_le_mul (half i a) (half j a)
          (mul_nonneg (by norm_num) (cap j a).1) (N.nn i a)
        linarith only [hh]

end QD.Queens.Frame
end
end PartEnvelope

-- Couple.lean
section PartCouple
/-! Common-child contraction for two positive expansions on a finite set.
No assumption of independence, strict positivity of child values, or
normalization of the raw coefficients is needed. -/

noncomputable section
namespace Terminal.Cofactor
open Finset
variable {ι : Type} {s : Finset ι} {p q w R : ι → ℝ} {D η e B : ℝ}

/-- After subtracting a common submass, at most 1-η of either normalized
law can contribute to the difference between the two weighted averages. -/
theorem couple (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (nq : ∀ i ∈ s, 0 ≤ q i) (wp : ∀ i ∈ s, w i ≤ p i) (wq : ∀ i ∈ s, w i ≤ q i)
    (overlap : η ≤ ∑ i ∈ s, w i) (upper : η ≤ 1) (hd : 0 ≤ D)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+(1-η)*D) * ∑ i ∈ s, q i*R i := by
  have ne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hp
    norm_num at hp
  obtain ⟨j,hj,low⟩ := exists_min_image s R ne
  have lo : R j ≤ ∑ i ∈ s, q i*R i := by
    calc
      _ = ∑ i ∈ s, q i * R j := by rw [← sum_mul,hq,one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (nq i hi)
  have pHigh : (∑ i ∈ s, (p i - w i) * R i) ≤
      ∑ i ∈ s, (p i - w i) * ((1+D)*R j) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ratio i hi j hj) (sub_nonneg.mpr (wp i hi))
  have qLow : (∑ i ∈ s, (q i - w i) * R j) ≤ ∑ i ∈ s, (q i - w i) * R i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (sub_nonneg.mpr (wq i hi))
  rw [← sum_mul,sum_sub_distrib,hp] at pHigh
  rw [← sum_mul,sum_sub_distrib,hq] at qLow
  simp only [sub_mul,sum_sub_distrib] at pHigh qLow
  have chk := mul_le_mul_of_nonneg_right (sub_le_sub_left overlap 1) (mul_nonneg hd (nn j hj))
  have cover := mul_le_mul_of_nonneg_left lo (mul_nonneg (sub_nonneg.mpr upper) hd)
  linarith only [pHigh,qLow,chk,cover]

/-- Unnormalized finite weights. A zero total on the left gives a trivial
bound. All divisions in the overlap hypothesis are Lean real divisions. -/
theorem coupleWeights (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (totals : (∑ i ∈ s, p i) ≤ (1+e) * ∑ i ∈ s, q i)
    (overlap : η ≤ ∑ i ∈ s, min (p i / ∑ j ∈ s, p j) (q i / ∑ j ∈ s, q j))
    (upper : η ≤ 1) (hd : 0 ≤ D) (he : 0 ≤ e)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+e)*(1+(1-η)*D) * ∑ i ∈ s, q i*R i := by
  have hn := sub_nonneg.mpr upper
  have hq : 0 ≤ ∑ i ∈ s, q i * R i := sum_nonneg fun i hi => mul_nonneg (nq i hi) (nn i hi)
  rcases (sum_nonneg np).eq_or_lt with hz|pos
  · have z := (sum_eq_zero_iff_of_nonneg np).mp hz.symm
    rw [sum_eq_zero (s:=s) (f:=fun i => p i*R i) (fun i hi => by rw [z i hi,zero_mul])]
    positivity
  have pos' : 0 < ∑ i ∈ s, q i :=
    pos_of_mul_pos_right (pos.trans_le totals) (by positivity)
  have Q : ∀ i ∈ s, 0 ≤ q i / ∑ j ∈ s, q j := fun i hi => div_nonneg (nq i hi) pos'.le
  have H := couple (s:=s) (p:=fun i => p i / ∑ j ∈ s, p j)
    (q:=fun i => q i / ∑ j ∈ s, q j)
    (by simp only [div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ pos.ne'])
    (by simp only [div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ pos'.ne'])
    Q (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _) overlap upper hd nn ratio
  have avg (u : ι → ℝ) :
      ∑ i ∈ s, u i / (∑ j ∈ s, u j) * R i = (∑ i ∈ s, u i * R i)/(∑ j ∈ s, u j) := by
    simp only [div_eq_mul_inv,←sum_mul,mul_right_comm (u _) _ (R _)]
  rw [avg,avg,←mul_div_assoc,div_le_div_iff₀ pos pos'] at H
  apply le_of_mul_le_mul_right _ pos'
  refine H.trans ?_
  have h := mul_le_mul_of_nonneg_left totals
    (show 0 ≤ (1+(1-η)*D) * ∑ i ∈ s, q i*R i by positivity)
  convert h using 1
  ring

theorem coupleAdd (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (totals : (∑ i ∈ s, p i) ≤ (1+e) * ∑ i ∈ s, q i)
    (overlap : η ≤ ∑ i ∈ s, min (p i / ∑ j ∈ s, p j) (q i / ∑ j ∈ s, q j))
    (lower : 0 ≤ η) (upper : η ≤ 1) (hd : 0 ≤ D) (cap : D ≤ B) (he : 0 ≤ e)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+(1-η)*D+e*(1+B)) * ∑ i ∈ s, q i*R i := by
  refine (coupleWeights np nq totals overlap upper hd he nn ratio).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i hi => mul_nonneg (nq i hi) (nn i hi))
  linarith only [mul_le_mul_of_nonneg_left cap he,mul_nonneg he (mul_nonneg lower hd)]

end Terminal.Cofactor
end
end PartCouple

-- SharedMass.lean
section PartSharedMass
/-! A common submass for adjacent-row expansions after deleting columns.
The domination hypothesis on the normalized coefficients remains explicit. -/

noncomputable section
namespace Terminal.Cofactor
open Finset
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem sharedMass (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 0 < H)
    (i j : Fin m) (J : Finset (Fin m)) (loss : (J.card:ℝ)*(H/m) ≤ q/(2*H))
    (p r : Fin m → ℝ)
    (left : ∀ l ∈ Jᶜ, U i l / 6 ≤ p l) (right : ∀ l ∈ Jᶜ, U j l / 6 ≤ r l) :
    q/(12*H) ≤ ∑ l ∈ Jᶜ, min (p l) (r l) := by
  let w (l) := min (U i l) (U j l)
  have gram : gramRows U i j ≤ (H/m) * ∑ l, w l := by
    rw [gramRows,mul_sum]
    apply sum_le_sum
    intro l _
    unfold w
    rcases le_total (U i l) (U j l) with hl|hl
    · rw [min_eq_left hl,mul_comm (U i l)]
      exact mul_le_mul_of_nonneg_right (D.cap j l) (D.nn i l)
    · rw [min_eq_right hl]
      exact mul_le_mul_of_nonneg_right (D.cap i l) (D.nn j l)
  have total : q/H ≤ ∑ l, w l := by
    apply (div_le_iff₀ hH).mpr
    have cmp := (D.mix i j).trans gram
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hm,mul_comm H] at cmp
    exact cmp
  have deleted : ∑ l ∈ J, w l ≤ (J.card:ℝ)*(H/m) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun l _ => (min_le_left _ _).trans (D.cap i l))
  have rest : (∑ l ∈ Jᶜ, w l) ≤ 6 * ∑ l ∈ Jᶜ, min (p l) (r l) := by
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    have a : w l ≤ U i l := min_le_left _ _
    have b : w l ≤ U j l := min_le_right _ _
    rcases le_total (p l) (r l) with le|le
    · rw [min_eq_left le]
      linarith only [a,left l hl]
    · rw [min_eq_right le]
      linarith only [b,right l hl]
  rw [← sum_add_sum_compl J w] at total
  have d₂ : q/(2*H) = (q/H)/2 := by ring
  have d₁₂ : q/(12*H) = (q/H)/12 := by ring
  rw [d₂] at loss
  rw [d₁₂]
  linarith only [total,deleted,loss,rest]

end Terminal.Cofactor
end
end PartSharedMass

-- Window.lean
section PartWindow
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ} {P : MatrixW m} {A : Coeff m} {C B δ η : ℝ} {r : ℕ}

def err (C B m r : ℝ) := 64*C*B*(r+1)^3/m^2

structure Window (C B δ η : ℝ) : Prop where
  cap : 1 ≤ C
  bound : 0 ≤ B
  width : 0 < δ
  widthOne : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  small : 8*B*δ ≤ 1
  cost : 512*C*B*δ ≤ η

variable {I J : Finset (Fin m)}

theorem Window.clamp (W : Window C B δ η) (hm : 0 < (m:ℝ)) (L : Caps A (B/m))
    (eq : I.card = J.card) (lo : 1 ≤ J.card) (inWin : (J.card:ℝ)^2 ≤ δ*m) :
    1/2 ≤ F A I J ∧ F A I J ≤ 3/2 := by
  have B0 := W.bound
  have dim : 1 ≤ (J.card:ℝ) := by exact_mod_cast lo
  have sm : 2*(J.card:ℝ)*(J.card+1)*(B/m) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right W.small hm.le,
      mul_le_mul_of_nonneg_right inWin B0,
      mul_le_mul_of_nonneg_right (show (J.card:ℝ) ≤ (J.card:ℝ)^2 by nlinarith) B0]
  have h := abs_le.mp ((L.g_bound eq).trans sm)
  unfold F
  constructor <;> linarith only [h]

theorem Window.smallErr (W : Window C B δ η) (hm : 0 < (m:ℝ))
    (inWin : ((r:ℝ)+1)^2 ≤ δ*m) : 0 ≤ err C B m r ∧ err C B m r ≤ η/8 := by
  have C0 : 0 ≤ C := le_trans zero_le_one W.cap
  have B0 := W.bound
  have d0 := W.width
  have d1 := W.widthOne
  refine ⟨by unfold err; positivity,?_⟩
  have cmp : ((r:ℝ)+1)^3 ≤ δ*(m:ℝ)^2 := calc
    _ ≤ ((r:ℝ)+1)^4 := pow_le_pow_right₀ (by simp) (by decide)
    _ = (((r:ℝ)+1)^2)^2 := by ring
    _ ≤ (δ*m)^2 := pow_le_pow_left₀ (sq_nonneg _) inWin 2
    _ ≤ δ*(m:ℝ)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [err,div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_left cmp (show 0 ≤ C*B by positivity),
    mul_le_mul_of_nonneg_right W.cost (sq_nonneg (m:ℝ))]

def weights (P : MatrixW m) (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :=
  P i j * F A (insert i I) (insert j J) / F A I J

structure GoodLaw (p v : Fin m → ℝ) (J : Finset (Fin m)) (e : ℝ) : Prop where
  nn : ∀ j ∈ Jᶜ, 0 ≤ v j
  total : |(∑ j ∈ Jᶜ, v j) - 1| ≤ e/4
  cover : ∀ j ∈ Jᶜ, p j/6 ≤ v j / ∑ k ∈ Jᶜ, v k

theorem Window.good (W : Window C B δ η) (hm : 0 < (m:ℝ)) (L : Caps A (B/m))
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ C/m) (law : RowLaws P A)
    (eq : I.card = J.card) (lo : 1 ≤ J.card) (inWin : ((J.card:ℝ)+1)^2 ≤ δ*m)
    {i : Fin m} (hi : i ∉ I) : GoodLaw (P i) (weights P A I J i) J (err C B m J.card) := by
  have p := W.clamp hm L eq lo (by nlinarith [Nat.cast_nonneg (α:=ℝ) J.card])
  have pp : 0 < F A I J := by linarith only [p]
  have hchild (j) (hj : j ∈ Jᶜ) : 1/2 ≤ F A (insert i I) (insert j J) := by
    have hc := card_insert_of_notMem (mem_compl.mp hj)
    exact (W.clamp hm L (by rw [card_insert_of_notMem hi,hc,eq]) (by rw [hc];omega)
      (by rw [hc,Nat.cast_add,Nat.cast_one];exact inWin)).1
  have nnv (j) (hj : j ∈ Jᶜ) : P i j/3 ≤ weights P A I J i j := by
    rw [weights,le_div_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_left p.2 (nn i j),
      mul_le_mul_of_nonneg_left (hchild j hj) (nn i j)]
  have total : |(∑ j ∈ Jᶜ, weights P A I J i j) - 1| ≤ err C B m J.card / 4 := by
    have h := law.error L (fun i j => by rw [abs_of_nonneg (nn i j)]; exact cap i j) eq hi
    have s := W.smallErr hm inWin
    simp only [weights,div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv]
    rw [div_sub_one pp.ne',abs_div,abs_of_pos pp,div_le_iff₀ pp]
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left p.1 (by have := s.1; positivity)))
    have nonneg : 0 ≤ C * B := mul_nonneg (le_trans zero_le_one W.cap) W.bound
    have v := Nat.cast_nonneg (α:=ℝ) J.card
    have q : (J.card:ℝ)*(2*J.card*(J.card+1)+(3+4*J.card)) ≤ 8*((J.card:ℝ)+1)^3 := by
      nlinarith only [v,sq_nonneg (J.card:ℝ),pow_nonneg v 3]
    unfold err
    field_simp
    linarith only [mul_le_mul_of_nonneg_left q nonneg]
  have E := W.smallErr hm inWin
  have Z := abs_le.mp total
  have pos : 0 < ∑ j ∈ Jᶜ, weights P A I J i j := by linarith only [E,Z,W.upper]
  refine ⟨fun j hj => le_trans (div_nonneg (nn i j) (by norm_num)) (nnv j hj),total,?_⟩
  intro j hj
  rw [le_div_iff₀ pos]
  have z : ∑ j ∈ Jᶜ, weights P A I J i j ≤ 2 := by linarith only [E,Z,W.upper]
  linarith only [mul_le_mul_of_nonneg_left z (nn i j), nnv j hj]

end Cofactor
end
end PartWindow

-- RatioControl.lean
section PartRatioControl
/-! A scalar comparison for adjacent minors. The matrix expansion,
common mass estimate and initial floor comparison are hypotheses here.
Only the row step has a fixed contraction. -/

noncomputable section
namespace Terminal

structure RatioControl (R S : ℕ → ℝ) (m δ η C L : ℝ) : Prop where
  pos : 0 < m
  window : 1 ≤ δ*m
  width : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  cap : 0 ≤ C
  error : 0 ≤ L
  crude : ∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*m → R r ≤ 3*C*m^2 ∧ S r ≤ 3*C*m^2
  step : ∀ r : ℕ, 1 ≤ r → ((r:ℝ)+1)^2 ≤ δ*m →
    R r ≤ L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*S (r+1) ∧
    S r ≤ L*((r:ℝ)+1)^3/m^2 + (1+η/8)*R (r+1)

namespace RatioControl
variable {R S : ℕ → ℝ} {m δ η C L H A : ℝ}

private lemma square_step {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (h : b ≤ 1+a) : b^2 ≤ 1+3*a := by
  have p := pow_le_pow_left₀ hb h 2
  nlinarith only [p,mul_le_mul_of_nonneg_left hu ha]

private lemma shift_bound (hη : 0 < η) (h1 : η ≤ 1) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (r : ℝ) (hr : 0 ≤ r) :
    (1+η/8)*(r+1+H)^8 ≤ (1+η/4)*(r+H)^8 := by
  let u := η/512
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1/512 := by unfold u; linarith
  have s := square_step hu (by linarith) (by positivity : 0 ≤ 1+u) le_rfl
  have t := square_step (by positivity : 0 ≤ 3*u) (by linarith) (by positivity) s
  have w := square_step (by positivity : 0 ≤ 3*(3*u)) (by linarith) (by positivity) t
  rw [←pow_mul,←pow_mul] at w
  have h : (1+η/8)*(1+u)^8 ≤ 1+η/4 := by
    have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+η/8)
    unfold u at e ⊢
    norm_num at e
    linarith only [e,hη,mul_le_mul_of_nonneg_left h1 hη.le]
  have hw : r+1+H ≤ (1+u)*(r+H) := by
    unfold u
    linarith only [shift,mul_nonneg hη.le hr]
  calc
    _ ≤ (1+η/8)*((1+u)*(r+H))^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hw 8) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right h (by positivity)

def budget (m H A r : ℝ) := A*(r+H)^8/m^2

private lemma advance (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η)
    {r : ℕ} (hr : 1 ≤ r) (next : ((r:ℝ)+1)^2 ≤ δ*m)
    (ih : R (r+1) ≤ (1-η/2)*budget m H A (r+1) ∧ S (r+1) ≤ budget m H A (r+1)) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  have he := h.mixing
  have hev := h.upper
  have hc := h.error
  have hcost : L*((r:ℝ)+1)^3/m^2 ≤ (η/4)*budget m H A r := by
    rw [budget,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have pow_le : ((r:ℝ)+1)^3 ≤ ((r:ℝ)+H)^8 :=
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hH (r:ℝ)) 3).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r]) (by decide : 3 ≤ 8))
    linarith only [mul_le_mul_of_nonneg_left pow_le hc,
      mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ ((r:ℝ)+H)^8)]
  have scale : (1+η/8)*budget m H A (r+1) ≤ (1+η/4)*budget m H A r := by
    unfold budget
    rw [←mul_div_assoc,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left
      (shift_bound he hev hH shift r (Nat.cast_nonneg _)) ha]
  have hb : 0 ≤ budget m H A r := by unfold budget; positivity
  have hq : 0 ≤ 1-η/2 := by linarith
  obtain ⟨stepR,stepS⟩ := h.step r hr next
  constructor
  · have d := mul_le_mul_of_nonneg_left ih.2
      (mul_nonneg (by positivity : 0 ≤ 1+η/8) (sub_nonneg.mpr hev))
    have v := mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr hev)
    linarith only [d,v,hcost,stepR,mul_nonneg (sq_nonneg η) hb]
  · have d := mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ 1+η/8)
    have v := mul_le_mul_of_nonneg_left scale hq
    linarith only [d,v,hcost,stepS,mul_nonneg (sq_nonneg η) hb]

private lemma last (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (ha : 0 ≤ A) (boundary : 6*C ≤ A*δ^4) {r : ℕ}
    (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) (stop : δ*m < ((r:ℝ)+1)^2) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  have he := h.upper
  have hp := h.pos
  have cmp : (δ*m)^4 ≤ ((r:ℝ)+H)^8 := by
    rw [show 8 = 2*4 from rfl, pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans h.window)
      (stop.le.trans (pow_le_pow_left₀ (by positivity) (add_le_add_right hH (r:ℝ)) 2)) 4
  have big : 6*C*m^2 ≤ budget m H A r := by
    rw [budget,le_div_iff₀ (by positivity : 0 < m^2)]
    linarith only [mul_le_mul_of_nonneg_left cmp ha,
      mul_le_mul_of_nonneg_right boundary (by positivity : 0 ≤ m^4)]
  have hb : 0 ≤ budget m H A r := by unfold budget; positivity
  obtain ⟨p,q⟩ := h.crude r hr eligible
  constructor
  · linarith only [p,big,mul_le_mul_of_nonneg_right he hb]
  · linarith only [q,big,hb]

private theorem envelopeAux (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4)
    (N : ℕ) (large : m ≤ N) (r : ℕ) (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  by_cases next : ((r:ℝ)+1)^2 ≤ δ*m
  · apply advance h hH shift ha cost hr next
    simpa only [Nat.cast_add,Nat.cast_one] using envelopeAux h hH shift ha cost boundary N large (r+1) (by omega)
      (by rw [Nat.cast_add,Nat.cast_one]; exact next)
  · exact last h hH ha boundary hr eligible (lt_of_not_ge next)
termination_by N-r
decreasing_by
  have hsmall : (r:ℝ)+1 ≤ N := by
    nlinarith only [next,large,mul_le_mul_of_nonneg_right h.width h.pos.le,
      Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)]
  have hnat : r+1 ≤ N := by exact_mod_cast hsmall
  omega

theorem first (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4) :
    R 1 ≤ A*(1+H)^8/m^2 ∧ S 1 ≤ A*(1+H)^8/m^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt m
  have e := envelopeAux h hH shift ha cost boundary N hN.le 1 le_rfl (by simpa using h.window)
  rw [Nat.cast_one] at e
  have hb : 0 ≤ budget m H A 1 := by unfold budget; positivity
  exact ⟨e.1.trans (mul_le_of_le_one_left hb (by linarith only [h.mixing])),e.2⟩

end RatioControl
end Terminal
end
end PartRatioControl

-- InductiveCap.lean
section PartInductiveCap
/-! Lift the scalar envelope to monotone comparison predicates.
At each depth use the better of the floor estimate and a single recursive
step. This does not require maxima of ratios or division by a minor. -/

noncomputable section
namespace Terminal

structure PropControl (R S : ℕ → ℝ → Prop) (m δ η C L : ℝ) : Prop where
  pos : 0 < m
  window : 1 ≤ δ*m
  width : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  cap : 0 ≤ C
  error : 0 ≤ L
  crude : ∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*m → R r (3*C*m^2) ∧ S r (3*C*m^2)
  step : ∀ r : ℕ, 1 ≤ r → ((r:ℝ)+1)^2 ≤ δ*m →
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → R (r+1) x → S (r+1) y →
    R r (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*y) ∧
    S r (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*x)
  monoR : ∀ r x y, R r x → x ≤ y → R r y
  monoS : ∀ r x y, S r x → x ≤ y → S r y

namespace PropControl
variable {R S : ℕ → ℝ → Prop} {m δ η C L H A : ℝ}

private def limits (m δ η C L : ℝ) (r : ℕ) : ℕ → ℝ × ℝ
  | 0 => (3*C*m^2, 3*C*m^2)
  | n+1 =>
    if ((r:ℝ)+1)^2 ≤ δ*m then
      let p := limits m δ η C L (r+1) n
      (min (3*C*m^2) (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*p.2),
       min (3*C*m^2) (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*p.1))
    else (3*C*m^2, 3*C*m^2)

private lemma take_min {P : ℝ → Prop} {x y : ℝ} (p : P x) (q : P y) : P (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem valid (h : PropControl R S m δ η C L)
    (n r : ℕ) (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) :
    let p := limits m δ η C L r n
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ R r p.1 ∧ S r p.2 := by
  have cap := h.cap
  have e := h.error
  have mix := h.mixing
  have gap := sub_nonneg.mpr h.upper
  have nonneg : 0 ≤ 3*C*m^2 := by positivity
  induction n generalizing r with
  | zero => exact ⟨nonneg,nonneg,h.crude r hr eligible⟩
  | succ n ih =>
    rw [limits]
    by_cases next : ((r:ℝ)+1)^2 ≤ δ*m
    · rw [if_pos next]
      let p := limits m δ η C L (r+1) n
      obtain ⟨hx,hy,pr,ps⟩ := ih (r+1) (by omega) (by push_cast; exact next)
      obtain ⟨qr,qs⟩ := h.step r hr next p.1 p.2 hx hy pr ps
      obtain ⟨cr,cs⟩ := h.crude r hr eligible
      refine ⟨le_min nonneg ?_,le_min nonneg ?_,take_min cr qr,take_min cs qs⟩
      · exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) gap) hy)
      · exact add_nonneg (by positivity) (mul_nonneg (by positivity) hx)
    · rw [if_neg next]
      exact ⟨nonneg,nonneg,h.crude r hr eligible⟩

private theorem controls (h : PropControl R S m δ η C L)
    (N : ℕ) (large : m ≤ N) :
    RatioControl (fun r => (limits m δ η C L r (N-r)).1)
      (fun r => (limits m δ η C L r (N-r)).2) m δ η C L := by
  refine ⟨h.pos,h.window,h.width,h.mixing,h.upper,h.cap,h.error,?_,?_⟩
  · intro r _ _
    cases N-r with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n =>
      rw [limits]
      split
      · exact ⟨min_le_left _ _,min_le_left _ _⟩
      · exact ⟨le_rfl,le_rfl⟩
  · intro r _ next
    have hsmall : (r:ℝ)+1 ≤ N := by
      nlinarith only [next,large,mul_le_mul_of_nonneg_right h.width h.pos.le,
        Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)]
    have hnat : r+1 ≤ N := by exact_mod_cast hsmall
    rw [show N-r = (N-(r+1))+1 by omega,limits,if_pos next]
    exact ⟨min_le_right _ _,min_le_right _ _⟩

theorem first (h : PropControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4) :
    R 1 (A*(1+H)^8/m^2) ∧ S 1 (A*(1+H)^8/m^2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt m
  have E := (controls h N hN.le).first hH shift ha cost boundary
  obtain ⟨_,_,p,q⟩ := valid h (N-1) 1 le_rfl (by simpa using h.window)
  exact ⟨h.monoR _ _ _ p E.1,h.monoS _ _ _ q E.2⟩

end PropControl
end Terminal
end
end PartInductiveCap

-- Neighbor.lean
section PartNeighbor
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

abbrev MinFun (m : ℕ) := Finset (Fin m) → Finset (Fin m) → ℝ
def rev (M : MinFun m) : MinFun m := fun I J => M J I

def Adj (M : MinFun m) (A : Coeff m) (r : ℕ) (x : ℝ) : Prop :=
  ∀ (I J : Finset (Fin m)), I.card + 1 = r → J.card = r →
    ∀ i ∉ I, ∀ l ∉ I,
      M (insert i I) J / F A (insert i I) J ≤ (1+x) * (M (insert l I) J / F A (insert l I) J)

structure Oriented (M : MinFun m) (P : MatrixW m) (A : Coeff m) (C B : ℝ) : Prop where
  positive : ∀ I J, 0 ≤ M I J
  expand : ∀ {I J : Finset (Fin m)}, I.card = J.card → ∀ {i}, i ∉ I →
    M I J = ∑ j ∈ Jᶜ, P i j * M (insert i I) (insert j J)
  floor : ∀ i j, 1/(m:ℝ)^3 ≤ P i j
  cap : ∀ i j, P i j ≤ C/m
  law : RowLaws P A
  bound : Caps A (B/m)

end Cofactor
end
end PartNeighbor

-- NeighborStep.lean
section PartNeighborStep
/-! Expand two adjacent minors along their differing rows.
The resulting normalized weights are on exactly the same children. -/
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m r : ℕ} {M : MinFun m} {P : MatrixW m} {A : Coeff m} {C B δ η θ x : ℝ}

def Share (P : MatrixW m) (δ θ : ℝ) : Prop :=
  ∀ (i l : Fin m) (J : Finset (Fin m)), 1 ≤ J.card → (J.card:ℝ)^2 ≤ δ*m →
    ∀ p v : Fin m → ℝ, (∀ j ∈ Jᶜ, P i j/6 ≤ p j) → (∀ j ∈ Jᶜ, P l j/6 ≤ v j) →
      θ ≤ ∑ j ∈ Jᶜ, min (p j) (v j)

lemma share_pos {q : ℝ} (D : Dense P C q) (hm : 0 < (m:ℝ)) (hc : 0 < C)
    (loss : δ*C ≤ q/(2*C)) : Share P δ (q/(12*C)) := by
  intro i l J h w p v a b
  apply Terminal.Cofactor.sharedMass D hm hc i l J _ p v a b
  have hh : 1 ≤ (J.card:ℝ) := by exact_mod_cast h
  rw [← mul_div_assoc]
  refine le_trans ?_ loss
  rw [div_le_iff₀ hm]
  have z : (J.card:ℝ) ≤ δ*m := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right z hc.le]

lemma share_zero (nn : ∀ i j, 0 ≤ P i j) : Share P δ 0 := by
  intro i l J _ _ p v a b
  exact sum_nonneg fun j hj => le_min ((div_nonneg (nn i j) (by norm_num)).trans (a j hj))
    ((div_nonneg (nn l j) (by norm_num)).trans (b j hj))

lemma mass_ratio {p v e : ℝ} (hp : |p-1| ≤ e/4) (hv : |v-1| ≤ e/4)
    (he : 0 ≤ e) (h1 : e ≤ 1) : p ≤ (1+e)*v := by
  have h := (abs_le.mp hv).1
  have half : 1/2 ≤ v := by linarith
  linarith only [(abs_le.mp hp).2,h,mul_le_mul_of_nonneg_left half he]

lemma Oriented.nn (O : Oriented M P A C B) (i j) : 0 ≤ P i j :=
  le_trans (by positivity) (O.floor i j)

theorem Oriented.step (O : Oriented M P A C B) (W : Window C B δ η)
    (hm : 0 < (m:ℝ)) (lo : 1 ≤ r) (next : ((r:ℝ)+1)^2 ≤ δ*m)
    (s : Share P δ θ) (up : θ ≤ 1) (hx : 0 ≤ x) (child : Adj (rev M) A.swap (r+1) x) :
    Adj M A r (err C B m r + (1+η/8)*(1-θ)*x) := by
  intro I J hI hJ i hi l hl
  have a : (insert i I).card = J.card := by rw [card_insert_of_notMem hi,hI,hJ]
  have b : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,hI,hJ]
  have w : 1 ≤ J.card := hJ ▸ lo
  have n : ((J.card:ℝ)+1)^2 ≤ δ*m := by rw [hJ]; exact next
  have small : (J.card:ℝ)^2 ≤ δ*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) J.card]
  by_cases same : l = i
  · subst l
    have d := (W.clamp hm O.bound a w small).1
    have z := (W.smallErr hm next).1
    have hη := W.mixing
    apply le_mul_of_one_le_left (div_nonneg (O.positive _ _) (by linarith only [d]))
    exact le_add_of_nonneg_right (add_nonneg z (mul_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr up)) hx))
  have li : l ∉ insert i I := by simp [same,hl]
  have il : i ∉ insert l I := by simp [Ne.symm same,hi]
  let K := insert l (insert i I)
  have size : K.card = r+1 := by rw [show K = _ from rfl,card_insert_of_notMem li,a,hJ]
  let Y (j) := M K (insert j J) / F A K (insert j J)
  have denom (j) (hj : j ∈ Jᶜ) : 0 < F A K (insert j J) := by
    have cj : (insert j J).card = r+1 := by rw [card_insert_of_notMem (mem_compl.mp hj),hJ]
    have cc := W.clamp hm O.bound (size.trans cj.symm) (by omega)
      (by rw [cj,Nat.cast_add,Nat.cast_one];exact next)
    linarith only [cc.1]
  have ny (j) (hj : j ∈ Jᶜ) : 0 ≤ Y j := div_nonneg (O.positive _ _) (denom j hj).le
  have rr (j) (hj : j ∈ Jᶜ) (k) (hk : k ∈ Jᶜ) : Y j ≤ (1+x)*Y k := by
    have c := child J K (by omega) size j (mem_compl.mp hj) k (mem_compl.mp hk)
    simpa only [Y,rev,F,swap_g] using c
  have expansion (R : Finset (Fin m)) (eq : R.card = J.card) (v) (hv : v ∉ R)
      (common : insert v R = K) :
      M R J / F A R J = ∑ j ∈ Jᶜ, weights P A R J v j * Y j := by
    rw [O.expand eq hv,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j hj
    unfold weights Y
    rw [common]
    have nz := (denom j hj).ne'
    rw [div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = P v j * M K (insert j J) * (F A R J)⁻¹ *
          (F A K (insert j J) * (F A K (insert j J))⁻¹) := by rw [mul_inv_cancel₀ nz,mul_one]
      _ = _ := by ring
  have G := W.good hm O.bound O.nn O.cap O.law a w n li
  have H := W.good hm O.bound O.nn O.cap O.law b w n il
  obtain ⟨ep,es⟩ := W.smallErr hm n
  have rt := mass_ratio G.total H.total ep (es.trans (by linarith only [W.upper]))
  have co := s l i J w small _ _ G.cover H.cover
  have res := Terminal.Cofactor.coupleWeights G.nn H.nn rt co up hx ep ny rr
  rw [expansion _ a l li rfl,expansion _ b i il (insert_comm i l I)]
  refine res.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg (fun j hj => mul_nonneg (H.nn j hj) (ny j hj))))
  rw [← hJ]
  linarith only [mul_le_mul_of_nonneg_right es (mul_nonneg (sub_nonneg.mpr up) hx)]
end Cofactor
end
end PartNeighborStep

-- Crude.lean
section PartCrude
/-! The entry floor yields a comparison with an error allowed to grow
quadratically in the original matrix size. Only the two parent F values
need positive lower bounds. -/

noncomputable section
namespace Cofactor
open Finset Terminal

theorem Oriented.crude {m r : ℕ} {M : MinFun m} {P : MatrixW m}
    {A : Coeff m} {C B δ η : ℝ} (O : Oriented M P A C B) (W : Window C B δ η)
    (hm : 0 < (m:ℝ)) (lo : 1 ≤ r) (win : (r:ℝ)^2 ≤ δ*m) :
    Adj M A r (3*C*(m:ℝ)^2) := by
  intro I J size card i hi l hl
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one W.cap
  have left : (insert i I).card = J.card := by rw [card_insert_of_notMem hi,size,card]
  have right : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,size,card]
  have p := W.clamp hm O.bound left (by rw [card];exact lo) (by rw [card];exact win)
  have q := W.clamp hm O.bound right (by rw [card];exact lo) (by rw [card];exact win)
  have pi : 0 < F A (insert i I) J := by linarith only [p]
  have pl : 0 < F A (insert l I) J := by linarith only [q]
  have raw : M (insert i I) J ≤ C*(m:ℝ)^2*M (insert l I) J := by
    by_cases ie : i = l
    · subst l
      have dim : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from Nat.zero_lt_of_lt i.isLt)
      exact le_mul_of_one_le_left (O.positive _ _) (one_le_mul_of_one_le_of_one_le W.cap
        (one_le_pow₀ dim))
    have ih : i ∉ insert l I := by simp [ie,hi]
    have lh : l ∉ insert i I := by simp [Ne.symm ie,hl]
    rw [O.expand left lh,O.expand right ih,insert_comm l i,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have cap : P l j ≤ C*(m:ℝ)^2*P i j := calc
      _ ≤ C/m := O.cap _ _
      _ = C*(m:ℝ)^2*(1/(m:ℝ)^3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (O.floor _ _) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cap (O.positive _ _)
  rw [← mul_div_assoc,div_le_div_iff₀ pi pl]
  have aux : C*(m:ℝ)^2*F A (insert l I) J ≤
      (1+3*C*(m:ℝ)^2)*F A (insert i I) J := by
    have sn : 0 ≤ C*(m:ℝ)^2 := by positivity
    linarith only [pi,mul_le_mul_of_nonneg_left p.1 sn,mul_le_mul_of_nonneg_left q.2 sn]
  exact (mul_le_mul_of_nonneg_right raw pl.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right aux (O.positive (insert l I) J)])

end Cofactor
end
end PartCrude

-- Choose.lean
section PartChoose
/-! A single choice of depth and error parameters for each set of
density constants. None depends on the order of the matrix. -/

noncomputable section
namespace Cofactor
open Filter

theorem choose_window {C q B : ℝ} (hC : 1 ≤ C) (hq : 0 < q)
    (hq1 : q ≤ 1) (hb : 0 ≤ B) :
    ∃ δ H A : ℝ, Window C B δ (q/(12*C)) ∧ δ*C ≤ q/(2*C) ∧
      1 ≤ H ∧ 512 ≤ (q/(12*C))*H ∧ 0 ≤ A ∧
      4*(64*C*B) ≤ A*(q/(12*C)) ∧ 6*C ≤ A*δ^4 := by
  let η := q/(12*C)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have pos : 0 < η := by unfold η; positivity
  have up : η ≤ 1 := (div_le_one (by positivity : 0 < 12*C)).mpr (by linarith)
  let δ := η/(C + 512*C*B)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*C + 512*C*B*δ = η := by
    rw [mul_comm (512*C*B), ← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  have l : δ*C ≤ η := by linarith only [eq,show 0 ≤ 512*C*B*δ by positivity]
  have r : 512*C*B*δ ≤ η := by linarith only [eq,show 0 ≤ δ*C by positivity]
  have width : δ ≤ 1 := (le_mul_of_one_le_right hd.le hC).trans (l.trans up)
  have small : 8*B*δ ≤ 1 := by
    refine le_trans ?_ (r.trans up)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) hb) hd.le
  let A := 4*(64*C*B)/η + 6*C/δ^4
  refine ⟨δ,512/η,A,⟨hC,hb,hd,width,pos,up,small,r⟩,?_,?_,?_,?_,?_,?_⟩
  · exact l.trans (div_le_div_of_nonneg_left hq.le (by positivity) (by linarith only [hc]))
  · exact (one_le_div pos).mpr (by linarith only [up])
  · change 512 ≤ η * (512/η)
    rw [mul_div_cancel₀ _ pos.ne']
  · unfold A
    positivity
  · exact (div_le_iff₀ pos).mp (le_add_of_nonneg_right (by positivity))
  · exact (div_le_iff₀ (by positivity : 0 < δ^4)).mp (le_add_of_nonneg_left (by positivity))

theorem eventually_ready {δ H A : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, 0 < (m:ℝ) ∧ 1 ≤ δ*m ∧
      A*(1+H)^8/(m:ℝ)^2 ≤ 1/10 := by
  have E (a : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop a)
  filter_upwards [E 1,E (1/δ),E (10*A*(1+H)^8)] with m h hd' big
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le h
  refine ⟨hm,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hd'
  · rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    linarith only [big, show (m:ℝ) ≤ (m:ℝ)^2 by rw [sq]; exact le_mul_of_one_le_right hm.le h]

end Cofactor
end
end PartChoose

-- Budget.lean
section PartBudget
/-! A trace estimate for a small correction against the original inverse.
All budgets count absolute entries, even for nonsymmetric corrections. -/
noncomputable section
namespace QD.Finish
open Finset Matrix Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Product estimates adapted from the private helpers in ZBounds.
omit [DecidableEq ι] in
theorem productRow (H P : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |(H*P) i j| ≤ ∑ k, |H i k| * (∑ j, |P k j|) := by
  simp only [Matrix.mul_apply, mul_sum]
  rw [sum_comm (f:=fun k j => |H i k| * |P k j|)]
  apply sum_le_sum
  intro j _
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => H i k * P k j) univ

omit [DecidableEq ι] in
private theorem productBounds (H P : Matrix ι ι ℝ) (K b L : ℝ)
    (hk : 0 ≤ K) (hb : 0 ≤ b)
    (hrow : ∀ i, ∑ j, |H i j| ≤ K) (hcol : ∀ j, ∑ i, |H i j| ≤ K)
    (prow : ∀ i, ∑ j, |P i j| ≤ b) (ptot : ∑ i, ∑ j, |P i j| ≤ L) :
    (∀ i, ∑ j, |(H*P) i j| ≤ K*b) ∧ (∑ i, ∑ j, |(H*P) i j| ≤ K*L) := by
  constructor
  · intro i
    refine (productRow H P i).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) hb))
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (prow k) (abs_nonneg _)
  · refine (sum_le_sum (s:=univ) (fun i _ => productRow H P i)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ptot hk)
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro k _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol k) (sum_nonneg fun _ _ => abs_nonneg _)

omit [DecidableEq ι] in
lemma tr_bound (A B : Matrix ι ι ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (bound : ∀ i j, |A i j| ≤ a) (mass : ∑ i, ∑ j, |B i j| ≤ b) :
    |trace (A*B)| ≤ a*b := by
  rw [trace_mul_comm]
  unfold Matrix.trace
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left mass ha))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (bound j i) (abs_nonneg _)

def loss (C K R L : ℝ) := 2*K*R*(K*L) + (2*K*C)*L

theorem small_change (M E : Matrix ι ι ℝ) {m C K R L : ℝ}
    (hm : 0 < m) (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (ne : M.det ≠ 0)
    (inv : ∀ i j, |M⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤ K*2*(C/m))
    (rwH : ∀ i, ∑ j, |M⁻¹ i j| ≤ K) (clH : ∀ j, ∑ i, |M⁻¹ i j| ≤ K)
    (rwE : ∀ i, ∑ j, |E i j| ≤ R/m) (totE : ∑ i, ∑ j, |E i j| ≤ L)
    (big : 2*K*R ≤ m) :
    (M+E).det ≠ 0 ∧
    |log (M+E).det - log M.det - trace E| ≤ loss C K R L / m := by
  let Z := M⁻¹ * E
  let d := K*(R/m)
  have dn : 0 ≤ d := by unfold d; positivity
  have ds : d ≤ 1/2 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [big]
  obtain ⟨rows,total⟩ := productBounds M⁻¹ E K (R/m) L hk (by positivity) rwH clH rwE totE
  obtain ⟨zn,logErr⟩ := logDetError Z dn ds rows total
  have quad := tr_bound Z Z dn (fun i j =>
    (single_le_sum (f:=fun a => |Z i a|) (fun a _ => abs_nonneg _) (mem_univ j)).trans
      (rows i)) total
  have first := tr_bound (M⁻¹-1) E (by positivity : 0 ≤ K*2*(C/m)) inv totE
  rw [sub_mul,one_mul,trace_sub] at first
  have eq : M + E = M * (1+Z) := by
    rw [mul_add,mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr ne),
      one_mul]
  rw [eq,det_mul,Real.log_mul ne zn]
  refine ⟨mul_ne_zero ne zn,?_⟩
  have scale : 2*(K*L)*d^2 ≤ d*(K*L) := by
    have H := mul_le_mul_of_nonneg_right ds (show 0 ≤ 2*d*(K*L) by positivity)
    linarith only [H]
  have pos : 0 ≤ d*(K*L) := by positivity
  rw [show loss C K R L/m = 2*(d*(K*L)) + K*2*(C/m)*L by unfold loss d;ring]
  change |trace Z - trace E| ≤ _ at first
  rw [abs_le] at first quad logErr ⊢
  constructor <;> linarith only [first,quad,logErr,scale,pos]

end QD.Finish
end
end PartBudget

-- Pad.lean
section PartPad
/-! Extending a compact matrix by zero away from active labels. -/
noncomputable section
namespace QD.Finish
open Finset Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (A : Matrix ι ι ℝ)

def incl (e : ι ↪ κ) : Matrix κ ι ℝ := Matrix.of fun i j => if e j = i then 1 else 0

def pad (e : ι ↪ κ) (A : Matrix ι ι ℝ) : Matrix κ κ ℝ := incl e * A * (incl e)ᵀ

omit [DecidableEq ι] [Fintype κ] in
lemma pad_off {i j : κ} (h : i ∉ Set.range e ∨ j ∉ Set.range e) : pad e A i j = 0 := by
  rcases h with hi|hj
  · have z (k) : e k ≠ i := fun b => hi ⟨k,b⟩
    simp [pad,Matrix.mul_apply,incl,z]
  · have z (k) : e k ≠ j := fun b => hj ⟨k,b⟩
    simp [pad,Matrix.mul_apply,incl,z]

omit [DecidableEq ι] [Fintype κ] in
lemma pad_on (i j : ι) : pad e A (e i) (e j) = A i j := by
  classical
  simp [pad,Matrix.mul_apply,incl,e.injective.eq_iff]

omit [DecidableEq ι] [Fintype κ] in
lemma pad_sub (B : Matrix ι ι ℝ) : pad e (A-B) = pad e A - pad e B := by
  rw [pad,pad,pad,Matrix.mul_sub,Matrix.sub_mul]

lemma pad_det : (1 + pad e A).det = (1 + A).det := by
  have E : (incl e)ᵀ * incl e = 1 := by
    ext i j
    simp [Matrix.mul_apply,incl,Matrix.one_apply,e.injective.eq_iff,Function.swap,eq_comm]
  rw [pad,Matrix.det_one_add_mul_comm,← Matrix.mul_assoc,E,Matrix.one_mul]

omit [DecidableEq ι] in
lemma sum_image_eq (f : κ → ℝ) (off : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ j, f (e j) := by
  rw [← sum_image e.injective.injOn]
  symm
  exact sum_subset (subset_univ _) fun i _ h => off _ (fun ⟨j,hj⟩ =>
    h (mem_image.mpr ⟨j,mem_univ _,hj⟩))

omit [DecidableEq ι] in
theorem pad_norms {d L : ℝ} (hd : 0 ≤ d)
    (row : ∀ i, ∑ j, |A i j| ≤ d) (total : ∑ i, ∑ j, |A i j| ≤ L) :
    (∀ i, ∑ j, |pad e A i j| ≤ d) ∧ (∑ i, ∑ j, |pad e A i j| ≤ L) ∧
      (pad e A).trace = A.trace := by
  have off (i) (hi : i ∉ Set.range e) : ∑ j, |pad e A i j| = 0 :=
    sum_eq_zero fun j _ => by rw [pad_off e A (Or.inl hi),abs_zero]
  have onAxis (i) : ∑ j, |pad e A (e i) j| = ∑ j, |A i j| := by
    rw [sum_image_eq e (fun j => |pad e A (e i) j|) (fun j h => by
      rw [pad_off e A (Or.inr h),abs_zero])]
    simp only [pad_on]
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      rw [onAxis]
      exact row l
    · rwa [off _ h]
  · rw [sum_image_eq e _ off]
    simp only [onAxis]
    exact total
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [sum_image_eq e (fun i => pad e A i i) (fun i h => pad_off e A (Or.inl h))]
    simp only [pad_on]
end QD.Finish
end
end PartPad

-- Active.lean
section PartActive
/-! The compact shifted axis block on enumerated rows and columns is
exactly the restriction of the ambient shifted off-identity matrix. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ}

def indexAxes (f : Frame n) (r u : Fin f.m ↪ Fin n) : (Fin f.m ⊕ Fin f.m) ↪ Label n where
  toFun := Sum.elim (fun i => rowTag (r i)) (fun j => colTag (u j))
  inj' := by
    rintro (i|i) (j|j) <;> simp [rowTag,colTag]

def AA (f : Frame n) : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i ≠ 0 ∧ f.g j ≠ 0 then offMatrix (support f.T) f.P f.g f.m i j else 0

theorem axisIndex (f : Frame n) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (i : Label n) :
    f.g i ≠ 0 ↔ i ∈ Set.range (f.indexAxes r u) := by
  rw [ne_eq,f.off_axes,mem_compl,not_not,mem_union,rows,cols,←hr,←hu]
  constructor
  · rintro (h|h)
    · obtain ⟨_,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨.inl a,rfl⟩
    · obtain ⟨_,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨.inr a,rfl⟩
  · rintro ⟨(i|j),rfl⟩
    · exact Or.inl (mem_image_of_mem rowTag (mem_image_of_mem r (mem_univ i)))
    · exact Or.inr (mem_image_of_mem colTag (mem_image_of_mem u (mem_univ j)))

private theorem sameRows (f : Frame n) (i j : Fin n) :
    neighbour (support f.T) f.P (rowTag i) (rowTag j) = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  simp [rowTag,labels] at hi
  subst i
  simp [rowTag,labels]

private theorem sameCols (f : Frame n) (i j : Fin n) :
    neighbour (support f.T) f.P (colTag i) (colTag j) = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  simp [colTag,labels] at hi
  subst i
  simp [colTag,labels]

theorem actualAxes (f : Frame n) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (i j : Fin f.m ⊕ Fin f.m) :
    f.AA (f.indexAxes r u i) (f.indexAxes r u j) = Terminal.axisOff (f.entries r u) i j := by
  have pos (i : Fin f.m) : f.g (rowTag (r i)) = 1 := by
    simp [g,signed,rows,cols,rowTag,colTag,←hr]
  have neg (j : Fin f.m) : f.g (colTag (u j)) = -1 := by
    simp [g,signed,rows,cols,rowTag,colTag,←hu]
  have cross (i j : Fin f.m) :
      neighbour (support f.T) f.P (rowTag (r i)) (colTag (u j)) = f.entries r u i j := by
    change _ = matrix f.T f.P (rowTag (r i)) (colTag (u j))
    rw [matrixExpansion,neighbour,star,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : rowTag (r i) ∈ b
    · simp [h,show colTag (u j) ≠ rowTag (r i) by simp [colTag,rowTag]]
    · simp [h]
  have active (i : Fin f.m ⊕ Fin f.m) : f.g (f.indexAxes r u i) ≠ 0 :=
    (f.axisIndex r u hr hu _).mpr ⟨i,rfl⟩
  rw [AA,Matrix.of_apply,if_pos ⟨active i,active j⟩,offMatrix]
  have left (i : Fin f.m) : f.indexAxes r u (.inl i) = rowTag (r i) := rfl
  have right (j : Fin f.m) : f.indexAxes r u (.inr j) = colTag (u j) := rfl
  rcases i with i|i <;> rcases j with j|j <;> simp only [left,right]
  · simp [Terminal.axisOff,sameRows,pos]
  · simp [Terminal.axisOff,cross,pos,neg,sub_eq_add_neg,neg_div]
  · rw [neighbour_symm,cross]
    simp [Terminal.axisOff,pos,neg,sub_eq_add_neg,neg_div]
  · simp [Terminal.axisOff,sameCols,neg]

end QD.Queens.Frame
end
end PartActive

-- PrivateDiag.lean
section PartPrivateDiag
/-! Private diagonal block in the original label space. The inactive axes
and all unused diagonal coordinates give zero rows of DD. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ} (f : Frame n)

def DD : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i = 0 ∧ f.g j = 0 then neighbour (support f.T) f.P i j else 0

variable {f} {C c δ k : ℝ}

theorem DD_nonneg (A : f.atLevel C c δ k) (i j : Label n) : 0 ≤ f.DD i j := by
  have P := (Margins.regular A).toParent
  rw [DD, Matrix.of_apply]
  split
  · exact sum_nonneg fun b hb => ite_nonneg (P.weights b (mem_filter.mp hb).1).1 le_rfl
  · exact le_rfl

theorem DD_symm (f : Frame n) (i j : Label n) : f.DD i j = f.DD j i := by
  simp only [DD,Matrix.of_apply,neighbour_symm _ _ i j,and_comm]

theorem offAxisStar (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    {i : Label n} (hi : f.g i = 0) : (star (support f.T) i).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb e he
  obtain ⟨hb,hib⟩ := mem_filter.mp hb
  obtain ⟨he,hie⟩ := mem_filter.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hr,hc⟩ := Margins.mask A x hx
  apply congrArg labels
  apply unique_diag clear hx hy
  rcases i with (i|i)|(i|i)
  · simp [labels] at hib
    subst i
    simp [g,signed,rows,cols,rowTag,colTag,hr] at hi
  · simp [labels] at hib
    subst i
    simp [g,signed,rows,cols,rowTag,colTag,hc] at hi
  · simp [labels] at hib hie
    exact Or.inl (hib.symm.trans hie)
  · simp [labels] at hib hie
    exact Or.inr (hib.symm.trans hie)

theorem offAxisSum (A : f.atLevel C c δ k) {b : Finset (Label n)}
    (hb : b ∈ support f.T) (v : ℝ) :
    ∑ i ∈ b, (if f.g i = 0 then v else 0) = 2*v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := Margins.mask A x hx
  simp [labels,g,signed,rows,cols,rowTag,colTag,hr,hc,two_mul]

/-- Summing a scalar test over a row amounts to evaluating it at
the one private cell, if present. -/
theorem DD_row_fun (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (F : ℝ → ℝ) (zero : F 0 = 0) (i : Label n) :
    (∑ j, F (f.DD i j)) =
      if f.g i = 0 then ∑ b ∈ star (support f.T) i, F (f.P b) else 0 := by
  by_cases hi : f.g i = 0
  · rw [if_pos hi]
    by_cases h : (star (support f.T) i).Nonempty
    · obtain ⟨b,hb⟩ := h
      have eq : star (support f.T) i = {b} :=
        eq_singleton_iff_unique_mem.mpr ⟨hb,fun _ hy => card_le_one.mp (offAxisStar A clear hi) _ hy _ hb⟩
      rw [eq,sum_singleton]
      have entry (j : Label n) : F (f.DD i j) =
          if j ∈ b.erase i then (if f.g j = 0 then F (f.P b) else 0) else 0 := by
        by_cases hj : f.g j = 0 <;> by_cases he : j ∈ b.erase i <;>
          simp [DD,neighbour,eq,hi,hj,he,zero,-mem_erase]
      simp_rw [entry]
      rw [sum_ite_mem,univ_inter]
      obtain ⟨hs,hib⟩ := mem_filter.mp hb
      have H := offAxisSum A hs (F (f.P b))
      rw [← add_sum_erase b _ hib, if_pos hi] at H
      linarith only [H]
    · have eq := not_nonempty_iff_eq_empty.mp h
      simp [DD,neighbour,eq,zero]
  · simp [DD,hi,zero]

theorem DD_sum_fun (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (F : ℝ → ℝ) (zero : F 0 = 0) :
    (∑ i, ∑ j, F (f.DD i j)) = 2 * ∑ b ∈ support f.T, F (f.P b) := by
  simp_rw [DD_row_fun A clear F zero]
  have term (i : Label n) : (if f.g i = 0 then ∑ b ∈ star (support f.T) i, F (f.P b) else 0) =
      ∑ b ∈ support f.T, if i ∈ b then (if f.g i = 0 then F (f.P b) else 0) else 0 := by
    by_cases h : f.g i = 0 <;> simp [h,star,sum_filter]
  simp_rw [term]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sum_ite_mem,univ_inter,offAxisSum A hb]

theorem DD_row (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) (i : Label n) :
    (∑ j, |f.DD i j|) ≤ C/f.m := by
  have P := (Margins.regular A).toParent
  have hC : 0 ≤ C := le_trans zero_le_one (Margins.caps A)
  have hc : 0 ≤ C/f.m := div_nonneg hC (Nat.cast_nonneg _)
  rw [DD_row_fun A clear abs abs_zero]
  split
  next hi =>
    have H := sum_le_card_nsmul (star (support f.T) i) (fun b => |f.P b|) (C/f.m) (by
      intro b hb
      have ha := P.weights b (mem_filter.mp hb).1
      rw [abs_of_nonneg ha.1]
      exact ha.2)
    rw [nsmul_eq_mul] at H
    exact H.trans (mul_le_of_le_one_left hc (by exact_mod_cast offAxisStar A clear hi))
  · exact hc

theorem DD_total (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) :
    (∑ i, ∑ j, |f.DD i j|) = 2*(f.m:ℝ) := by
  have P := (Margins.regular A).toParent
  rw [DD_sum_fun A clear abs abs_zero]
  apply congrArg ((2:ℝ)*·)
  refine Eq.trans ?_ P.total
  exact sum_congr rfl fun b hb => abs_of_nonneg (P.weights b hb).1

theorem DD_trace (f : Frame n) : Matrix.trace f.DD = 0 := by
  simp [Matrix.trace,DD,neighbour]

theorem DD_trace_sq (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) :
    Matrix.trace (f.DD*f.DD) = 2*sqMass (support f.T) f.P := by
  refine Eq.trans ?_ (DD_sum_fun A clear (fun x => x^2) (by norm_num))
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [DD_symm f j i,sq]

theorem DD_log (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (hm : C/f.m ≤ 1/2) :
    (1+f.DD).det ≠ 0 ∧
      |Real.log (1+f.DD).det + sqMass (support f.T) f.P| ≤ 4*(f.m:ℝ)*(C/f.m)^2 := by
  have hC : 0 ≤ C := le_trans zero_le_one (Margins.caps A)
  obtain ⟨unit,est⟩ := logDetError f.DD (div_nonneg hC (Nat.cast_nonneg _)) hm
    (DD_row A clear) (DD_total A clear).le
  refine ⟨unit,?_⟩
  rw [DD_trace,sub_zero,DD_trace_sq A clear,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at est
  convert est using 1
  ring

end QD.Queens.Frame
end
end PartPrivateDiag

-- Cross.lean
section PartCross
/-! Axis–diagonal corner of the original shifted matrix. Only the column
bound uses private diagonals. The trace counts four pairs per cell. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ} (f : Frame n)

def X : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) f.P i j else 0

structure CrossBounds (C : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ f.X i j
  cap : ∀ i j, f.X i j ≤ C/f.m
  row : ∀ i, ∑ j, f.X i j ≤ 2
  col : ∀ j, ∑ i, f.X i j ≤ 2*C/f.m
  total : ∑ i, ∑ j, f.X i j ≤ 4*(f.m:ℝ)
  tr : Matrix.trace (f.X * f.X.transpose) = 4*sqMass (support f.T) f.P

variable {f} {C c δ k : ℝ}

private lemma abs_signed (f : Frame n) (i : Label n) (hi : f.g i ≠ 0) : |f.g i| = 1 := by
  by_cases hr : i ∈ rows f.R
  · simp [g,signed,hr,disjoint_left.mp (axisDisjoint f.R f.U) hr]
  · have hc : i ∈ cols f.U := by
      by_contra hc
      simp [g,signed,hr,hc] at hi
    simp [g,signed,hr,hc]

private lemma cross_row_sum (A : f.atLevel C c δ k) (p : Finset (Label n) → ℝ)
    (i : Label n) :
    (∑ j, if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      2 * (|f.g i| * load (support f.T) p i) := by
  by_cases hi : f.g i = 0
  · simp [hi]
  have B := Margins.regular A
  have H (j : Label n) : (if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      neighbour (support f.T) p i j * (1-|f.g j|) := by
    by_cases hj : f.g j = 0
    · simp [hi,hj]
    · simp [hj,abs_signed f j hj]
  simp_rw [H]
  rw [neighbourEval,abs_signed f i hi,one_mul,load,mul_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hs,hi'⟩ := mem_filter.mp hb
  have h : ∑ j ∈ b, (1-|f.g j|) = 2 := by
    rw [sum_sub_distrib,sum_const,B.lin.1 _ hs,nsmul_eq_mul]
    have z : ∑ j ∈ b, |f.g j| = 2 := B.axesCount _ hs
    rw [z]
    norm_num
  rw [← add_sum_erase b _ hi',abs_signed f i hi,sub_self,zero_add] at h
  rw [h,mul_comm]

private lemma cross_total (A : f.atLevel C c δ k) (p : Finset (Label n) → ℝ) :
    (∑ i, ∑ j, if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      4 * (∑ b ∈ support f.T, p b) := by
  simp_rw [cross_row_sum A]
  rw [← mul_sum,dot_load,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h : along (fun i => |f.g i|) b = 2 := (Margins.regular A).axesCount b hb
  rw [h]
  ring

private lemma cross_square (S : Board (Label n)) (p : Finset (Label n) → ℝ)
    (L : LinearBoard S) (i j : Label n) :
    neighbour S p i j * neighbour S p i j = neighbour S (fun b => (p b)^2) i j := by
  let U := (star S i).filter (fun b => j ∈ b.erase i)
  have size : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb e he
    have rb := mem_filter.mp hb
    have re := mem_filter.mp he
    have sb := mem_filter.mp rb.1
    have se := mem_filter.mp re.1
    have ub := mem_erase.mp rb.2
    have ue := mem_erase.mp re.2
    by_contra hne
    exact ub.1 (card_le_one.mp (L.2 b sb.1 e se.1 hne)
      j (mem_inter.mpr ⟨ub.2,ue.2⟩) i (mem_inter.mpr ⟨sb.2,se.2⟩))
  unfold neighbour
  rw [← sum_filter,← sum_filter]
  change (∑ b ∈ U, p b) * (∑ b ∈ U, p b) = ∑ b ∈ U, (p b)^2
  rcases eq_empty_or_nonempty U with hu|⟨b,hb⟩
  · simp [hu]
  · have eq : U = {b} := by
      ext e
      rw [mem_singleton]
      exact ⟨fun he => card_le_one.mp size e he b hb, fun he => he.symm ▸ hb⟩
    simp [eq,sq]

private lemma private_load (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (j : Label n) (hj : f.g j = 0) : load (support f.T) f.P j ≤ C/f.m := by
  have B := Margins.regular A
  have hs : ((star (support f.T) j).card : ℝ) ≤ 1 := by exact_mod_cast offAxisStar A clear hj
  have h := sum_le_card_nsmul (star (support f.T) j) f.P (C/f.m)
    (fun b hb => (B.weights b (mem_filter.mp hb).1).2)
  rw [nsmul_eq_mul] at h
  have hn : 0 ≤ C/f.m := div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_right hs hn).trans_eq (one_mul _))

theorem crossBounds (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) : f.CrossBounds C := by
  have B := Margins.regular A
  have hC : 0 ≤ C/f.m := div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [X,Matrix.of_apply]
    split
    · exact (neighbourCap B.toParent hC i j).1
    · exact le_rfl
  · intro i j
    simp only [X,Matrix.of_apply]
    split
    · exact (neighbourCap B.toParent hC i j).2
    · exact hC
  · intro i
    simp only [X,Matrix.of_apply]
    rw [cross_row_sum A]
    have hh : |f.g i| * load (support f.T) f.P i ≤ 1 :=
      mul_le_one₀ (B.axesBound _) (B.toParent.load_bounds _).1 (B.toParent.load_bounds _).2
    linarith only [hh]
  · intro j
    by_cases hj : f.g j = 0
    · have h (i : Label n) : f.X i j = neighbour (support f.T) f.P j i * |f.g i| := by
        rw [neighbour_symm _ _ j i]
        by_cases hi : f.g i = 0
        · simp [X,hi]
        · simp [X,hi,hj,abs_signed f i hi]
      simp_rw [h]
      rw [neighbourEval]
      have hsum : (∑ b ∈ star (support f.T) j, f.P b * ∑ i ∈ b.erase j, |f.g i|) =
          2 * load (support f.T) f.P j := by
        rw [load,mul_sum]
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hs,hj'⟩ := mem_filter.mp hb
        have z : ∑ i ∈ b, |f.g i| = 2 := B.axesCount _ hs
        rw [← add_sum_erase b _ hj',hj,abs_zero,zero_add] at z
        rw [z,mul_comm]
      rw [hsum,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (private_load A clear j hj) (by norm_num)
    · simp [X,hj]
      rw [mul_div_assoc]
      exact mul_nonneg (by norm_num) hC
  · simp only [X,Matrix.of_apply]
    rw [cross_total A, B.total]
    exact le_rfl
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    refine Eq.trans ?_ (cross_total A (fun b => (f.P b)^2))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [X,Matrix.of_apply]
    split
    · exact cross_square _ _ B.lin i j
    · exact zero_mul _

end QD.Queens.Frame
end
end PartCross

-- AxisDet.lean
section PartAxisDet
/-! The gauge factor is exactly two. This determinant identity only
requires the row and column sums and a positive order. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

theorem axisDet (U : MatrixW m) (hm : 0 < (m:ℝ))
    (row : ∀ i, ∑ j, U i j = 1) (col : ∀ j, ∑ i, U i j = 1) :
    (1 + axisOff U).det = 2 * (1 - (centered U).transpose * centered U).det := by
  let v : Fin m ⊕ Fin m → ℝ := fun _ => 1
  let w : Fin m ⊕ Fin m → ℝ := fun _ => 1/(2*(m:ℝ))
  let D := fromBlocks 1 (centered U) (centered U).transpose 1
  have gv : D * replicateCol Unit v = replicateCol Unit v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases i <;> simp [D,centered,replicateCol,v,Matrix.one_apply,sum_sub_distrib,
      row,col,hm.ne',nsmul_eq_mul]
  have base : D + replicateCol Unit v * replicateRow Unit w = 1 + axisOff U := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [D,centered,axisOff,Matrix.one_apply,Matrix.mul_apply,
      replicateCol,replicateRow,v,w] <;> ring
  have factor : 1 + axisOff U = D * (1 + replicateCol Unit v * replicateRow Unit w) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, gv, base]
  have rank : (1 + replicateCol Unit v * replicateRow Unit w).det = 2 := by
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,v,w,nsmul_eq_mul,Fintype.card_sum]
    field_simp
    ring
  rw [factor,det_mul,rank,show D.det = _ from
    det_fromBlocks_one₁₁ (centered U) (centered U).transpose 1,mul_comm]

end Terminal
end
end PartAxisDet

-- Shear.lean
section PartShear
/-! Exact triangular factorization. The error E uses only first-degree
and quadratic products. There is no inverse of a diagonal block. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Matrix Finish Terminal
variable {n : ℕ} (f : Frame n)
def fullMat := shiftedMat (support f.T) f.P f.s f.g f.m

lemma split_full (V : f.valid) :
    f.fullMat = 1 + f.AA + f.X + f.Xᵀ + f.DD := by
  obtain ⟨_,_,_,_,A⟩ := V
  ext i j
  have h : f.fullMat i j = (1 : Matrix (Label n) (Label n) ℝ) i j + offMatrix (support f.T) f.P f.g f.m i j := shiftedMat_entry (Margins.regular A).toParent i j
  rw [h]
  simp only [Matrix.add_apply,AA,DD,X,Matrix.transpose_apply,of_apply,offMatrix]
  by_cases hi : f.g i = 0 <;> by_cases hj : f.g j = 0 <;>
    simp [hi,hj,neighbour_symm _ _ j i]

lemma shear_det : (1 + f.X).det = 1 := by
  let D := diagonal (fun i => if f.g i = 0 then (0:ℝ) else 1)
  have dx : D*f.X = f.X := by
    ext i j
    by_cases h : f.g i = 0 <;> simp [D,diagonal_mul,X,h]
  have xd : f.X*D = 0 := by
    ext i j
    by_cases h : f.g j = 0 <;> simp [D,mul_diagonal,X,h]
  rw [← dx,det_one_add_mul_comm,xd,add_zero,det_one]

theorem pad_original (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    pad (f.indexAxes r u) (axisOff (f.entries r u)) = f.AA := by
  ext i j
  by_cases a : f.g i ≠ 0 ∧ f.g j ≠ 0
  · obtain ⟨a,rfl⟩ := (f.axisIndex r u hr hu i).mp a.1
    obtain ⟨b,rfl⟩ := (f.axisIndex r u hr hu j).mp a.2
    rw [pad_on,f.actualAxes r u hr hu]
  · have h := a
    rw [f.axisIndex r u hr hu,f.axisIndex r u hr hu,not_and_or] at h
    rw [pad_off _ _ h,AA,of_apply,if_neg a]

def deltaAxes (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m) :=
  pad (f.indexAxes r u) (axisOff U - axisOff (f.entries r u))
def repair (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m) :=
  f.deltaAxes r u U + f.X * f.Xᵀ + f.X * f.DD

theorem shear (V : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : MatrixW f.m) :
    f.fullMat + f.repair r u U =
      (1 + f.X) * (1 + pad (f.indexAxes r u) (axisOff U)) * (1 + f.Xᵀ) * (1 + f.DD) := by
  let A := pad (f.indexAxes r u) (axisOff U)
  have h (i) (hi : f.g i = 0) : i ∉ Set.range (f.indexAxes r u) :=
    fun H => (f.axisIndex r u hr hu i).mpr H hi
  have xa : f.X * A = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_right _ (pad_off _ _ (Or.inl (h k hk)))
    · simp [X,hk]
  have ax : A * f.Xᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_left (pad_off _ _ (Or.inr (h k hk))) _
    · simp [X,hk]
  have ad : A * f.DD = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_left (pad_off _ _ (Or.inr (h k hk))) _
    · simp [DD,hk]
  have xd : f.Xᵀ * f.DD = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0 <;> simp [DD,X,hk]
  have inner : (1 + f.X) * (1 + A) * (1 + f.Xᵀ) * (1+f.DD) =
      (1+f.X)*(1+A+f.Xᵀ+f.DD) := by
    rw [Matrix.mul_assoc (1+f.X), Matrix.mul_assoc (1+f.X)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ax, ad, xd,
      add_zero]
  rw [inner,repair,deltaAxes,pad_sub,pad_original f r u hr hu,split_full f V]
  change 1 + f.AA + f.X + f.Xᵀ + f.DD + (A - f.AA + f.X * f.Xᵀ + f.X * f.DD) = _
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,xa]
  noncomm_ring

theorem shear_product (V : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : MatrixW f.m) :
    (f.fullMat + f.repair r u U).det = (1 + axisOff U).det * (1 + f.DD).det := by
  have tr : (1 + f.Xᵀ).det = 1 := by
    simpa only [transpose_add, transpose_one, det_transpose] using
      (det_transpose (1 + f.X)).trans f.shear_det
  rw [shear f V r u hr hu,det_mul,det_mul,det_mul,pad_det,f.shear_det,tr,one_mul,mul_one]
end QD.Queens.Frame
end
end PartShear

-- Adjust.lean
section PartAdjust
/-! Entrywise relative errors give absolute row bounds on both axis
blocks. The perturbation is purely off-diagonal. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

theorem adjust (P U : MatrixW m) (d : ℝ) (hd : 0 ≤ d) (N : Near P U d)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1) :
    (∀ i, ∑ j, |(axisOff U - axisOff P) i j| ≤ d) ∧
    (∑ i, ∑ j, |(axisOff U - axisOff P) i j| ≤ 2*m*d) ∧
    (axisOff U - axisOff P).trace = 0 := by
  have E (i j) : |U i j - P i j| ≤ d*P i j := by
    obtain ⟨hl,hu⟩ := N.bounds i j
    have hp : 0 ≤ P i j :=
      nonneg_of_mul_nonneg_right ((N.nn i j).trans hu) (by linarith only [hd] : 0 < 1+d)
    have hdP := mul_nonneg hd hp
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hdP]
  have R (i) : ∑ j, |(axisOff U - axisOff P) i j| ≤ d := by
    rcases i with i|i
    · simp [Fintype.sum_sum_type,axisOff]
      exact (sum_le_sum (s:=univ) (fun j _ => E i j)).trans_eq (by rw [← mul_sum,row,mul_one])
    · simp [Fintype.sum_sum_type,axisOff]
      exact (sum_le_sum (s:=univ) (fun j _ => E j i)).trans_eq (by rw [← mul_sum,col,mul_one])
  refine ⟨R,?_,?_⟩
  · have H := sum_le_card_nsmul univ (fun i => ∑ j, |(axisOff U - axisOff P) i j|) d
        (fun i _ => R i)
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add] at H
    linarith only [H]
  · unfold Matrix.trace
    apply sum_eq_zero
    rintro (i|i) _ <;> simp [axisOff]

end Terminal

namespace QD.Queens.Frame
open Finset
variable {n : ℕ} {f : Frame n}

theorem gridSums (A : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    (∀ i, ∑ j, f.entries r u i j = 1) ∧ (∀ j, ∑ i, f.entries r u i j = 1) := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have K := core a.mask f.P
  obtain ⟨_,row,col⟩ := axisMass _ _ _ _ _ _ _ _ _ a.regular.toParent K (fun _ => rfl)
  constructor
  · intro i
    have mem : r i ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ i)
    have h := row (rowTag (r i)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (colTag (n:=n)) := by intro x y he; simpa [colTag] using he
    rw [cols,←hu,sum_image inj.injOn,sum_image u.injective.injOn] at h
    exact h
  · intro j
    have mem : u j ∈ f.U := hu ▸ mem_image_of_mem u (mem_univ j)
    have h := col (colTag (u j)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (rowTag (n:=n)) := by intro x y he; simpa [rowTag] using he
    rw [rows,←hr,sum_image inj.injOn,sum_image r.injective.injOn] at h
    exact h

end QD.Queens.Frame
end
end PartAdjust

-- Repair.lean
section PartRepair
/-! Explicit bounds on the correction. Each small row contains a part
from changing the active fit, two cross terms and no inactive mass. -/
noncomputable section
namespace QD.Finish
open Finset Matrix
variable {ι : Type} [Fintype ι]

theorem rows_left (H P : Matrix ι ι ℝ) (i : ι) {b : ℝ} (p : ∀ i, ∑ j, |P i j| ≤ b) :
    ∑ j, |(H*P) i j| ≤ (∑ j, |H i j|)*b := by
  refine (productRow H P i).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (p k) (abs_nonneg _)

lemma combine (A B D : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |(A+B+D) i j| ≤ (∑ j, |A i j|) + (∑ j, |B i j|) + ∑ j, |D i j| := by
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

end QD.Finish

namespace QD.Queens.Frame
open Finset Matrix Finish Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

def rowCost (C c k : ℝ) := allowanceCoeff C c k + 6*C
def totalCost (C c k : ℝ) := 2*allowanceCoeff C c k + 12*C

theorem repair_bounds (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m)) :
    (∀ i, ∑ j, |f.repair r u U i j| ≤ rowCost C c k/f.m) ∧
    (∑ i, ∑ j, |f.repair r u U i j| ≤ totalCost C c k) ∧
    (f.repair r u U).trace = 4*sqMass (support f.T) f.P := by
  have B := Margins.regular A
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one B.size
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one B.cap
  have d0 : 0 ≤ allowanceCoeff C c k/f.m := by
    have := Margins.overlap A
    unfold allowanceCoeff
    positivity
  obtain ⟨row,col⟩ := gridSums (f:=f) ⟨_,_,_,_,A⟩ r u hr hu
  obtain ⟨ar,atot,atrc⟩ := adjust _ _ _ d0 N row col
  obtain ⟨yr,ytot,ytr⟩ := pad_norms (f.indexAxes r u) _ d0 ar atot
  rw [atrc] at ytr
  have Xb := crossBounds A clear
  have tr (i) : ∑ j, |f.Xᵀ i j| ≤ 2*C/f.m := by
    simp only [transpose_apply,abs_of_nonneg (Xb.nn _ _)]
    exact Xb.col i
  have bound (i) : ∑ j, |f.repair r u U i j| ≤
      (∑ j, |f.deltaAxes r u U i j|) + (∑ j, f.X i j)*(3*C/f.m) := by
    refine (QD.Finish.combine _ _ _ _).trans ?_
    have a := rows_left f.X f.Xᵀ i tr
    have b := rows_left f.X f.DD i (DD_row A clear)
    simp only [abs_of_nonneg (Xb.nn i _)] at a b
    rw [show 3*C/(f.m:ℝ) = 2*C/f.m + C/f.m by ring,mul_add,← add_assoc]
    exact add_le_add (add_le_add le_rfl a) b
  refine ⟨fun i => (bound i).trans ?_,(sum_le_sum (s:=univ) (fun i _ => bound i)).trans ?_,?_⟩
  · exact (add_le_add (yr i)
      (mul_le_mul_of_nonneg_right (Xb.row i) (by positivity : 0 ≤ 3*C/f.m))).trans_eq
      (by unfold rowCost; ring)
  · rw [sum_add_distrib, ← sum_mul]
    exact (add_le_add ytot
      (mul_le_mul_of_nonneg_right Xb.total (by positivity : 0 ≤ 3*C/f.m))).trans_eq
      (by unfold totalCost; field_simp; ring)
  · have z : trace (f.X * f.DD) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [diag_apply,Matrix.mul_apply]
      refine sum_eq_zero fun j _ => ?_
      by_cases h : f.g i = 0 <;> simp [X,DD,h]
    rw [repair,trace_add,trace_add,Xb.tr,z,deltaAxes,ytr,zero_add,add_zero]
end QD.Queens.Frame
end
end PartRepair

-- GramGap.lean
section PartGramGap
/-! Quadratic-form spectral bound for the centered terminal matrix. -/

noncomputable section
namespace Terminal
open Finset
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem Dense.gramContraction (D : Dense U H q) (hm : 0 < (m:ℝ))
    (x : Fin m → ℝ) (zero : ∑ i, x i = 0) :
    (∑ j, (∑ i, U i j * x i)^2) ≤ (1-q) * ∑ i, (x i)^2 := by
  let K (i l : Fin m) := gramRows U i l - q/m
  have row (i) : ∑ l, K i l = 1-q := by
    have H₁ : ∑ l, gramRows U i l = 1 := by
      unfold gramRows
      rw [sum_comm]
      simp only [← mul_sum,D.col,mul_one,D.row]
    simp [K,sum_sub_distrib,H₁,nsmul_eq_mul]
    field_simp
  have sym (i l : Fin m) : K i l = K l i := by
    simp [K,gramRows,mul_comm]
  have spread (j : Fin m) :
      (∑ i, U i j * x i)^2 = ∑ i, ∑ l, (U i j*U l j) * (x i*x l) := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ i, ∑ l, K i l * (x i*x l) := by
      simp_rw [spread]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [K,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum,zero,mul_zero,sub_zero,gramRows]
    _ ≤ ∑ i, ∑ l, (K i l * x i^2 + K l i * x l^2)/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      have hk : 0 ≤ K i l := sub_nonneg.mpr (D.mix i l)
      rw [sym l i]
      linarith only [mul_nonneg hk (sq_nonneg (x i - x l))]
    _ = (1-q) * ∑ i, (x i)^2 := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,row]
      rw [sum_comm (f := fun i l => K l i * x l ^ 2)]
      simp only [← sum_mul,row,← mul_sum]
      ring

theorem Dense.contraction (D : Dense U H q) (hm : 0 < (m:ℝ)) (x : Fin m → ℝ) :
    (∑ i, (∑ j, centered U i j * x j)^2) ≤ (1-q) * ∑ j, x j^2 := by
  let y (i) := ∑ j, centered U i j * x j
  have zero : ∑ i, y i = 0 := by
    unfold y
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul]
    simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']
  have eq : ∑ j, (∑ i, U i j * y i) * x j = ∑ i, y i^2 := by
    have sub (j) : ∑ i, U i j * y i = ∑ i, y i * centered U i j := by
      simp only [centered,Matrix.of_apply,mul_sub,sum_sub_distrib,← sum_mul,zero,
        zero_mul,sub_zero]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [sub,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,sq]
  have hn : 0 ≤ ∑ j, x j^2 := sum_nonneg fun _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => ∑ i, U i j * y i) x
  rw [eq] at cs
  have comp := cs.trans (mul_le_mul_of_nonneg_right (D.gramContraction hm y zero) hn)
  change ∑ i, y i^2 ≤ _
  rcases le_or_gt (∑ i, y i^2) 0 with hz|hz
  · have hs : q ≤ 1 := by
      have hh : 0 < m := by exact_mod_cast hm
      let i : Fin m := ⟨0,hh⟩
      have mix := sum_le_sum (s:=univ) (fun l _ => D.mix i l)
      have norm : ∑ l, gramRows U i l = 1 := by
        unfold gramRows
        rw [sum_comm]
        simp only [← mul_sum,D.col,mul_one,D.row]
      rw [norm] at mix
      simpa [nsmul_eq_mul,show (m:ℝ)*(q/m) = q by field_simp] using mix
    exact hz.trans (mul_nonneg (sub_nonneg.mpr hs) hn)
  · apply le_of_mul_le_mul_left _ hz
    linarith only [comp]

end Terminal
end
end PartGramGap

-- GammaPos.lean
section PartGammaPos
/-! The sign of the shifted determinant, by the straight segment from
the identity. The spectral gap excludes a zero all along the segment. -/
namespace QD
open Matrix Polynomial Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_line_cont (Y : Matrix ι ι ℝ) :
    Continuous (fun t : ℝ => det (1+t • Y)) := by
  let p := det (1 + (X : ℝ[X]) • Y.map Polynomial.C)
  have he (x : ℝ) : p.eval x = det (1 + x • Y) := by
    simp [p, eval_det, ← Matrix.smul_eq_mul_diagonal]
  apply continuous_iff_continuousAt.mpr
  intro t
  simpa only [he] using (p.hasDerivAt t).continuousAt

theorem det_pos_of_gap (M : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    (gap : ∀ x : ι → ℝ, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * (M *ᵥ x) i) :
    0 < M.det := by
  let f := fun t : ℝ => det (1 + t • (M - 1))
  have hf : Continuous f := det_line_cont (M-1)
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = M.det := by simp [f]
  by_contra! h
  have hz : (0:ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf₀,hf₁]; exact ⟨h,zero_le_one⟩
  obtain ⟨t,⟨ht₀,ht₁⟩,ht⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hz
  have hu : IsUnit (1 + t • (M - 1)) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    let z := x-y
    have H : (1 + t • (M - 1)) *ᵥ z = 0 := by
      unfold z
      rw [mulVec_sub,he,sub_self]
    have hid : (1-t) * (∑ i, (z i)^2) + t * (∑ i, z i * (M *ᵥ z) i) = 0 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      have hi := congrFun H i
      rw [add_mulVec, one_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
      linarith only [congrArg (fun y : ℝ => y * z i) hi]
    have hp : 0 < 1 - t + t*γ := by
      rcases ht₀.eq_or_lt with h₀ | h₀
      · rw [← h₀]; norm_num
      · linarith only [ht₁, mul_pos h₀ hγ]
    have hq : ∑ i, (z i)^2 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hp
      linarith only [hid,mul_le_mul_of_nonneg_left (gap z) ht₀]
    funext i
    have hi := single_le_sum (f:=fun i => (z i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h₀ : z i = 0 := by nlinarith only [hi,hq]
    exact sub_eq_zero.mp h₀
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero ht

theorem Regular.gamma_pos {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ}
    {m C γ : ℝ} (A : Regular S p s g m C γ) : 0 < gammaDet S p s g m := by
  change 0 < (shiftedMat S p s g m).det
  apply det_pos_of_gap _ A.margin
  intro x
  rw [shiftedMat_mulVec]
  exact A.gap x
end QD
end PartGammaPos

-- PrivateT.lean
section PartPrivateT
/-! The two private slacks contribute a finite correction to log T.
The sums are over the actual surviving cells and original label universe.
The bound uses the maximum cell weight, independently of unused labels. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem gridSquares (A : f.atLevel C c δ k)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    Terminal.squares (f.entries r u) = sqMass (support f.T) f.P := by
  let G (x : Square n) := (if x ∈ f.T then f.P (labels x) else 0)^2
  have sub : f.T ⊆ f.R ×ˢ f.U := fun x hx => mem_product.mpr (Margins.mask A x hx)
  have ext : ∑ x ∈ f.T, (f.P (labels x))^2 = ∑ x ∈ f.R ×ˢ f.U, G x := by
    refine sum_subset_zero_on_sdiff sub ?_ ?_
    · intro x hx
      simp [G,(mem_sdiff.mp hx).2]
    · intro x hx
      simp [G,hx]
  rw [sqMass,support,sum_image labelsInjective.injOn,ext,sum_product,←hr,←hu,
    sum_image r.injective.injOn]
  simp only [sum_image u.injective.injOn]
  rfl

private theorem slackCharge (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (i : Label n) (hi : i ∈ (rows f.R ∪ cols f.U)ᶜ) :
    f.z i = ∑ x ∈ f.T, if i ∈ labels x then log (1-f.P (labels x)) else 0 := by
  by_cases live : ∃ x ∈ f.T, i ∈ labels x
  · obtain ⟨x,hx,h⟩ := live
    rw [sum_eq_single_of_mem x hx]
    · rw [if_pos h]
      rcases i with (a|a)|d
      · have : a = x.1 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_left _ (mem_image_of_mem rowTag (Margins.mask A x hx).1)))
      · have : a = x.2 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_right _ (mem_image_of_mem colTag (Margins.mask A x hx).2)))
      · rw [← private_slack (f:=f) ⟨_,_,_,_,A⟩ clear x hx d h,log_exp]
    · intro y hy ne
      refine if_neg fun g => ne (unique_diag clear hy hx ?_)
      rcases i with (a|a)|(d|d)
      · have e : a = x.1 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_left _ (mem_image_of_mem rowTag (Margins.mask A x hx).1)))
      · have e : a = x.2 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_right _ (mem_image_of_mem colTag (Margins.mask A x hx).2)))
      · simp [labels] at g h
        exact Or.inl (g.symm.trans h)
      · simp [labels] at g h
        exact Or.inr (g.symm.trans h)
  · have dead (x : Square n) (hx : x ∈ f.T) : i ∉ labels x :=
      fun h => live ⟨x,hx,h⟩
    have none : star (support f.T) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨hb,hi'⟩ := mem_filter.mp hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact dead x hx hi'
    have hz := Margins.bal A i
    rw [load,none,sum_empty,(Margins.diag A i hi).2] at hz
    rw [sum_eq_zero (fun x hx => if_neg (dead x hx))]
    simpa using hz

theorem privateLogs (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    (∑ i, f.z i) = f.axes r u + 2 * ∑ x ∈ f.T, log (1 - f.P (labels x)) := by
  rw [← sum_add_sum_compl (rows f.R ∪ cols f.U) f.z]
  congr 1
  · have ri : Function.Injective (rowTag (n:=n)) := by
      intro i j h
      simpa [rowTag] using h
    have ui : Function.Injective (colTag (n:=n)) := by
      intro i j h
      simpa [colTag] using h
    rw [sum_union (axisDisjoint _ _), rows, cols, ←hr, ←hu, sum_image ri.injOn,
      sum_image ui.injOn,sum_image r.injective.injOn,sum_image u.injective.injOn]
    rfl
  · rw [sum_congr rfl (slackCharge A clear),sum_comm,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have he : (rows f.R ∪ cols f.U)ᶜ ∩ labels x =
        {Sum.inr (.inl (diff x)), Sum.inr (.inr (plus x))} := by
      obtain ⟨a,b⟩ := Margins.mask A x hx
      ext l
      rcases l with (l|l)|(l|l) <;> simp [labels,rows,cols,rowTag,colTag,a,b]
    rw [sum_ite_mem _ _ (fun _ => log (1-f.P (labels x))), he]
    simp [two_mul]

private theorem scalarFit {p h : ℝ} (hp : 0 ≤ p) (hu : p ≤ h) (hh : h ≤ 1/2) :
    -2 * p - 2*log (1-p) ≤ p^2 + 4*p*h^2 := by
  have hl : 0 < 1-p := by linarith
  have h₀ : p ≤ -log (1-p) := by linarith only [log_le_sub_one_of_pos hl]
  have h₁ := sum_le_exp_of_nonneg (hp.trans h₀) 3
  rw [exp_neg, exp_log hl] at h₁
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁
  have h₂ : (1-p)⁻¹ ≤ 1+p+p^2+2*p^3 := by
    rw [inv_le_iff_one_le_mul₀ hl]
    linarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith) (pow_nonneg hp 3)]
  have h₃ : p^2 ≤ (-log (1-p))^2 := pow_le_pow_left₀ hp h₀ 2
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hp]

theorem privateT (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (hm : C/f.m ≤ 1/2) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    logT f.m f.z + f.axes r u ≤
      log ((f.m.factorial:ℝ)/(f.m:ℝ)^f.m) + sqMass (support f.T) f.P +
      4*(f.m:ℝ)*(C/f.m)^2 := by
  have sumP : ∑ x ∈ f.T, f.P (labels x) = f.m := by
    have e := (Margins.regular A).toParent.total
    rw [support,sum_image labelsInjective.injOn] at e
    exact e
  have localFit (x : Square n) (hx : x ∈ f.T) :=
    scalarFit (h:=C/f.m) (show 0 ≤ f.P (labels x) by rw [Margins.logs A x hx]; exact (exp_pos _).le)
      (Margins.weights A x hx).2 hm
  have bound := sum_le_sum localFit
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_mul,←mul_sum,sumP] at bound
  rw [logT,privateLogs A clear r u hr hu,sqMass,support,sum_image labelsInjective.injOn]
  linarith only [bound]

end QD.Queens.Frame
end
end PartPrivateT

-- GammaFinish.lean
section PartGammaFinish
/-! The terminal determinant comparison and an upper bound on the
predictor, uniform over the original board and the corrected matrix. -/
noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

def gramDet (U : MatrixW m) := (1 - (centered U)ᵀ * centered U).det

theorem Dense.positive (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    0 < gramDet U := by
  apply QD.det_pos_of_gap _ hq
  intro x
  let B := centered U
  have eq : ∑ i, x i * ((1-Bᵀ*B) *ᵥ x) i =
      (∑ i, (x i)^2) - ∑ i, ((B *ᵥ x) i)^2 := by
    rw [sub_mulVec,one_mulVec,←mulVec_mulVec]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
    congr 1
    · simp [sq]
    · change x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) = _
      rw [dotProduct_mulVec,vecMul_transpose]
      simp only [dotProduct,sq]
  rw [eq]
  have h : (∑ i, ((B *ᵥ x) i)^2) ≤ (1-q) * ∑ j, (x j)^2 := D.contraction hm x
  linarith only [h]
end Terminal

namespace QD.Queens.Frame
open Matrix Finset Terminal Real Finish
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

def cutoffDet (C c δ k : ℝ) :=
  max (2*C) (max (2*allowanceCoeff C c k) (2*boardK C c δ k*rowCost C c k))
def detCost (C c δ k : ℝ) :=
  loss C (boardK C c δ k) (rowCost C c k) (totalCost C c k) + 4*C^2
def fitCost (C c δ k : ℝ) := 4*C^2 + detCost C c δ k/2

theorem terminalGamma (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (large : cutoffDet C c δ k ≤ f.m) :
    |log (gammaDet (support f.T) f.P f.s f.g f.m) -
      (log 2 + log (gramDet U) - 5*sqMass (support f.T) f.P)| ≤ detCost C c δ k/f.m := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp large
  obtain ⟨h2,h3⟩ := max_le_iff.mp h2
  have B := Margins.regular A
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one B.cap
  have hk := Margins.overlap A
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one B.size
  have small : C/f.m ≤ 1/2 := by rw [div_le_iff₀ hm]; linarith only [h1]
  have K : 0 ≤ boardK C c δ k := by
    unfold boardK invConstant
    have := B.margin
    positivity
  have R : 0 ≤ rowCost C c k := by unfold rowCost allowanceCoeff; positivity
  have L : 0 ≤ totalCost C c k := by unfold totalCost allowanceCoeff; positivity
  obtain ⟨row,tot,tr⟩ := repair_bounds A clear r u hr hu U N
  obtain ⟨iv,rwH,clH⟩ := B.inverseBounds
  obtain ⟨ne,sc⟩ := small_change f.fullMat (f.repair r u U) hm hc.le K R L B.det_ne
    iv rwH clH row tot h3
  have dd := DD_log A clear small
  have gp := (dense A r u hr hu U N (by rw [div_le_iff₀ hm];linarith only [h2])).positive hm
    (by have := Margins.lo A; positivity)
  have factor : (f.fullMat+f.repair r u U).det = 2 * gramDet U * (1+f.DD).det := by
    rw [shear_product _ ⟨_,_,_,_,A⟩ r u hr hu U,axisDet U hm N.row N.col]
    rfl
  rw [tr,factor,log_mul (by positivity) dd.1,log_mul (by norm_num) gp.ne'] at sc
  have err := dd.2
  rw [show 4*(f.m:ℝ)*(C/f.m)^2 = 4*C^2/f.m by field_simp] at err
  change |log f.fullMat.det - _| ≤ _
  rw [abs_le,detCost,add_div]
  rw [abs_le] at sc err
  constructor <;> linarith only [sc,err]

theorem terminalFit (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (large : cutoffDet C c δ k ≤ f.m) :
    f.fit + f.axes r u - 2*squares (f.entries r u) ≤
      log ((f.m.factorial:ℝ)/(f.m:ℝ)^f.m) - log (gramDet U)/2 + fitCost C c δ k/f.m := by
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one (Margins.regular A).size
  have small : C/f.m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith only [(max_le_iff.mp large).1]
  have G := (abs_le.mp (terminalGamma A clear r u hr hu U N large)).1
  have T := privateT A clear small r u hr hu
  rw [show 4*(f.m:ℝ)*(C/f.m)^2 = 4*C^2/f.m by field_simp] at T
  rw [gridSquares A r u hr hu,fit,logF,fitCost,add_div,div_right_comm (detCost C c δ k)]
  linarith only [G,T]
end QD.Queens.Frame
end
end PartGammaFinish

-- LastMile.lean
section PartLastMile
noncomputable section
namespace Terminal
open Filter Real

def baseline (m : ℕ) := log ((m.factorial:ℝ)/(m:ℝ)^m)

end Terminal
end
end PartLastMile

-- PathDefs.lean
section PartPathDefs
noncomputable section
namespace Terminal.Path
open Finset Matrix Real
variable {m : ℕ}

def blend (U : MatrixW m) (t : ℝ) : MatrixW m :=
  fun i j => 1/(m:ℝ) + t * centered U i j

def first (P : MatrixW m) (i j : Fin m) :=
  ∑ σ : Equiv.Perm (Fin m), if σ i = j then ∏ k ∈ univ.erase i, P k (σ k) else 0

def G (U : MatrixW m) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + (-(t^2)) • ((centered U)ᵀ * centered U)

def response (U : MatrixW m) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  t • (centered U * (G U t)⁻¹)

def scoreD (U : MatrixW m) (t : ℝ) :=
  ∑ i, ∑ j, centered U i j * response U t i j

def stop (m : ℕ) := 1 - 1/(m:ℝ)^2

lemma blend_eq (U : MatrixW m) (t : ℝ) (i j : Fin m) :
    blend U t i j = (1-t)/(m:ℝ) + t*U i j := by
  simp only [blend,centered,of_apply]
  ring

lemma pos {U : MatrixW m} {t H q : ℝ} (D : Dense U H q) (hm : 0 < (m:ℝ))
    (h0 : 0 ≤ t) (h1 : t ≤ stop m) : 0 < perm (blend U t) := by
  have hp : 0 < 1-t := by
    unfold stop at h1
    linarith only [h1,show 0 < 1/(m:ℝ)^2 by positivity]
  refine sum_pos (fun σ _ => prod_pos fun i _ => ?_) univ_nonempty
  rw [blend_eq]
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg h0 (D.nn _ _))

end Terminal.Path
end
end PartPathDefs

-- Segment.lean
section PartSegment
noncomputable section
namespace Terminal.Path
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {t H q : ℝ}

theorem gram_id (D : Dense U H q) (hm : 0 < (m:ℝ)) (i k) :
    (centered U * (centered U)ᵀ) i k = gramRows U i k - 1/m := by
  have E (j) : centered U i j * centered U k j =
      U i j * U k j - U i j*(1/m) - U k j*(1/m) + (1/m)*(1/m) := by
    simp [centered]
    ring
  simp only [Matrix.mul_apply,transpose_apply,E,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,D.row, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,gramRows]
  field_simp
  ring

theorem on_segment (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : q ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Dense (blend U t) H q := by
  have tp := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have one : (m:ℝ)*(1/(m:ℝ)) = 1 := by field_simp
  have sums (i) : ∑ j, blend U t i j = 1 := by
    simp only [blend,centered,of_apply,sum_add_distrib,←mul_sum,sum_sub_distrib,D.row,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one,sub_self,mul_zero,add_zero]
  have cols (j) : ∑ i, blend U t i j = 1 := by
    simp only [blend,centered,of_apply,sum_add_distrib,←mul_sum,sum_sub_distrib,D.col,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one,sub_self,mul_zero,add_zero]
  refine ⟨?_,?_,sums,cols,?_⟩
  · intro i j
    rw [blend_eq]
    exact add_nonneg (by positivity) (mul_nonneg tp (D.nn _ _))
  · intro i j
    rw [blend_eq]
    have h := div_le_div_of_nonneg_right (show 1-t ≤ (1-t)*H from
      le_mul_of_one_le_right h1 hH) hm.le
    exact (add_le_add h (mul_le_mul_of_nonneg_left (D.cap i j) tp)).trans_eq (by ring)
  · intro i k
    have e (j) : blend U t i j * blend U t k j = t^2*(U i j*U k j) +
        ((1-t)/m*t)*(U i j + U k j) + ((1-t)/m)^2 := by rw [blend_eq,blend_eq];ring
    have E : gramRows (blend U t) i k = t^2*gramRows U i k + (1-t^2)/m := by
      simp only [gramRows,e,sum_add_distrib,←mul_sum,D.row,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring
    rw [E]
    have h := mul_le_mul_of_nonneg_left (D.mix i k) (sq_nonneg t)
    have h2 := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (show 0 ≤ 1-t^2 by nlinarith [ht.2]) hq) hm.le
    exact le_trans (le_of_eq (by ring)) (add_le_add h h2)

lemma centered_blend (U : MatrixW m) (t : ℝ) : centered (blend U t) = t • centered U := by
  ext i j
  simp [centered,blend]

theorem response_blend (U : MatrixW m) (t : ℝ) :
    response (blend U t) 1 = response U t := by
  have e : G (blend U t) 1 = G U t := by
    rw [G,G,centered_blend,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
    ring_nf
  rw [response,response,e,centered_blend,one_smul,Matrix.smul_mul]

theorem massB (D : Dense U H q) (hm : 0 < (m:ℝ)) :
    ∑ i, ∑ j, |centered U i j| ≤ 2*m := by
  have step (i) : ∑ j, |centered U i j| ≤ 2 := by
    calc
      _ ≤ ∑ j, (|U i j| + |1/(m:ℝ)|) := sum_le_sum fun j _ => abs_sub _ _
      _ = 2 := by
        simp only [abs_of_nonneg (D.nn i _), abs_of_pos (by positivity : 0 < 1/(m:ℝ)),
          sum_add_distrib,D.row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        ring
  exact (sum_le_sum (s:=univ) (fun i _ => step i)).trans_eq (by simp [mul_comm])
end Terminal.Path
end
end PartSegment

-- ResponseBound.lean
section PartResponseBound
/-! A response bound by subtracting a constant from each entry of the
row Gram kernel on a centered column. -/

noncomputable section
namespace Terminal.Path
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem response_cols (D : Dense U H q) (hm : 0 < (m:ℝ)) (j : Fin m) :
    ∑ i, response U 1 i j = 0 := by
  simp only [response,one_smul,Matrix.mul_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [← sum_mul]
  simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']

theorem response_eq (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    response U 1 - (centered U * (centered U)ᵀ) * response U 1 = centered U := by
  have E : G U 1 = 1 - (centered U)ᵀ * centered U := by
    simp [G,sub_eq_add_neg]
  have hu : IsUnit (G U 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  let B := centered U
  have H₀ : B * G U 1 = B - B * Bᵀ * B := by rw [E,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  rw [response,one_smul,←Matrix.mul_assoc,←Matrix.sub_mul,←H₀,
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]

theorem response_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (i j : Fin m) : |response U 1 i j| ≤ (H/q)/m := by
  let X := response U 1
  obtain ⟨k,_,maxi⟩ := exists_max_image (univ : Finset (Fin m)) (fun l => |X l j|)
    ⟨i,mem_univ i⟩
  let K (l : Fin m) := gramRows U k l - q/m
  have row : ∑ l, K l = 1-q := by
    have H₁ : ∑ l, gramRows U k l = 1 := by
      unfold gramRows
      rw [sum_comm]
      simp only [← mul_sum,D.col,mul_one,D.row]
    simp [K,sum_sub_distrib,H₁,nsmul_eq_mul]
    field_simp
  have pred : |∑ l, K l * X l j| ≤ (1-q)*|X k j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l, K l * |X k j| := by
        apply sum_le_sum
        intro l hl
        have h : 0 ≤ K l := sub_nonneg.mpr (D.mix k l)
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (maxi l hl) h
      _ = _ := by rw [←sum_mul,row]
  have eq : X k j - ∑ l, K l * X l j = centered U k j := by
    rw [←response_eq D hm hq,Matrix.sub_apply,Matrix.mul_apply]
    have zero := response_cols D hm j
    simp only [K,X,gram_id D hm,sub_mul,sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero]
  have diff : |X k j - ∑ l, K l * X l j| ≤ H/m := by
    rw [eq,centered,of_apply,abs_le]
    have lo := div_le_div_of_nonneg_right hH hm.le
    have hi : 0 ≤ 1/(m:ℝ) := by positivity
    constructor <;> linarith only [lo,hi,D.nn k j,D.cap k j]
  have tri := abs_sub_le (X k j) (∑ l, K l * X l j) 0
  rw [sub_zero,sub_zero] at tri
  refine (maxi i (mem_univ _)).trans ?_
  rw [div_right_comm,le_div_iff₀ hq]
  linarith only [tri,pred,diff]

end Terminal.Path
end
end PartResponseBound

-- Potentials.lean
section PartPotentials
/-! Row and column potentials for the cofactor expansion. Eliminate
the column potential and solve a centered finite Poisson equation. -/

noncomputable section
namespace Cofactor
open Finset Terminal

private lemma average_bound {m : ℕ} (u v : Fin m → ℝ) (M : ℝ)
    (hu : ∀ j, 0 ≤ u j) (mass : ∑ j, u j = 1) (hv : ∀ j, |v j| ≤ M) :
    |∑ j, u j * v j| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, u j * M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (hu j)]
      exact mul_le_mul_of_nonneg_left (hv j) (hu j)
    _ = _ := by rw [← sum_mul,mass,one_mul]

theorem potentials {m : ℕ} {P : MatrixW m} {H q : ℝ} (D : Dense P H q)
    (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q) (X : MatrixW m)
    (bound : ∀ i j, |X i j| ≤ (H/q)/m) :
    ∃ a b : Fin m → ℝ,
      (∀ i, a i + (∑ j, P i j * b j) + (∑ j, P i j * X i j) = 0) ∧
      (∀ j, b j + (∑ i, P i j * a i) + (∑ i, P i j * X i j) = 0) ∧
      (∀ i, |a i| ≤ (1+H/q+2*(H/q)/q)/m) ∧
      (∀ j, |b j| ≤ (1+H/q+2*(H/q)/q)/m) := by
  let d (i : Fin m) := ∑ j, P i j * X i j
  let e (j : Fin m) := ∑ i, P i j * X i j
  let z (i : Fin m) := (∑ j, P i j * e j) - d i
  have H0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  obtain ⟨kr,kc,_⟩ := residual P (H/m) (by positivity) D.nn D.cap D.row D.col
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib,sum_comm (f:=fun i j => P i j * e j)]
    simp only [← sum_mul,D.col,one_mul]
    unfold d e
    rw [sum_comm,sub_self]
  have bd (i) : |d i| ≤ (H/q)/m := average_bound (P i) (X i) _ (D.nn i) (D.row i) (bound i)
  have be (j) : |e j| ≤ (H/q)/m :=
    average_bound (fun i => P i j) (fun i => X i j) _ (fun i => D.nn i j) (D.col j)
      (fun i => bound i j)
  have bz (i) : |z i| ≤ 2*((H/q)/m) := by
    have pe := average_bound (P i) e _ (D.nn i) (D.row i) be
    apply (abs_sub _ _).trans
    linarith only [pe,bd i]
  obtain ⟨a,_,eq,est⟩ := poissonCentered (gramRows P) z (q/m) _ (by positivity)
    kr kc D.mix hz bz
  let b := fun j => -(e j) - ∑ i, P i j * a i
  have act (i) : ∑ k, gramRows P i k * a k = ∑ j, P i j * ∑ k, P k j * a k := by
    simp only [gramRows, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have ba (i) : |a i| ≤ (2*(H/q)/q)/m := by
    refine (est i).trans_eq ?_
    field_simp
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro i
    have h := eq i
    rw [act] at h
    change a i + (∑ j, P i j * b j) + d i = 0
    simp only [b,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib]
    unfold z at h
    linarith only [h]
  · intro j
    change b j + (∑ i, P i j * a i) + e j = 0
    unfold b
    ring
  · intro i
    exact (ba i).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hm.le)
  · intro j
    have pa := average_bound (fun i => P i j) a _ (fun i => D.nn i j) (D.col j) ba
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (be j) pa).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

end Cofactor
end
end PartPotentials

-- Coefficients.lean
section PartCoefficients
/-! Quadratic coefficients built from the centered Gram inverse. The same
response controls the two orientations of the minor recurrence. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path Matrix
variable {m : ℕ} {P : MatrixW m} {H q : ℝ}

def block (P X : MatrixW m) (i k : Fin m) :=
  (∑ j, P i j * X k j) - 1/(2*(m:ℝ))

private theorem blockEq (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (zero : ∀ i, ∑ j, X i j = 0) (i k : Fin m) :
    block P X i k = (centered P * Xᵀ) i k - 1/(2*(m:ℝ)) := by
  simp only [block,Matrix.mul_apply,transpose_apply,centered,of_apply,sub_mul,sum_sub_distrib,
    ←Finset.mul_sum,zero,mul_zero,sub_zero]

private theorem blockSymm (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (zero : ∀ i, ∑ j, X i j = 0) (sym : (centered P * Xᵀ)ᵀ = centered P * Xᵀ)
    (i k : Fin m) : block P X i k = block P X k i := by
  rw [blockEq P X zero,blockEq P X zero,←transpose_apply (centered P * Xᵀ) i k,sym]

private theorem blockRight (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (hm : 0 < (m:ℝ)) (col : ∀ j, ∑ i, P i j = 1) (zero : ∀ i, ∑ j, X i j = 0)
    (eq : Xᵀ - ((centered P)ᵀ * centered P) * Xᵀ = (centered P)ᵀ) (j k : Fin m) :
    X k j - ∑ i, P i j * block P X i k = P k j - 1/(2*(m:ℝ)) := by
  let B := centered P
  have cz (l) : ∑ i, B i l = 0 := by
    simp [B,centered,sum_sub_distrib,col,nsmul_eq_mul,hm.ne']
  have zz : ∑ i, (B * Xᵀ) i k = 0 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←Finset.sum_mul,cz,zero_mul,sum_const_zero]
  have e : (Bᵀ * B * Xᵀ) j k = ∑ i, P i j * (B * Xᵀ) i k := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [transpose_apply,show ∀ i, B i j = P i j - 1/(m:ℝ) from fun _ => rfl,
      sub_mul,sum_sub_distrib,←Finset.mul_sum,zz,mul_zero,sub_zero]
  have E : X k j - (Bᵀ * B * Xᵀ) j k = P k j - 1/(m:ℝ) :=
    congrArg (fun M => M j k) eq
  rw [e] at E
  simp only [blockEq P X zero, mul_sub,sum_sub_distrib,←Finset.sum_mul,col,one_mul]
  change X k j - ((∑ i, P i j * (B * Xᵀ) i k) - 1/(2*(m:ℝ))) = _
  rw [show (1:ℝ)/(m:ℝ) = 2*(1/(2*(m:ℝ))) by field_simp] at E
  linarith only [E]

private theorem blockCap (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = 1)
    (X : MatrixW m) (cap : ∀ i j, |X i j| ≤ (H/q)/m) (i k : Fin m) :
    |block P X i k| ≤ (1+H/q+2*(H/q)/q)/m := by
  have avg : |∑ j, P i j * X k j| ≤ (H/q)/m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, P i j * ((H/q)/m) := sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (nn i j)]
        exact mul_le_mul_of_nonneg_left (cap k j) (nn i j)
      _ = _ := by rw [←Finset.sum_mul,row,one_mul]
  refine (abs_sub _ _).trans ((add_le_add_left avg _).trans ?_)
  rw [abs_of_pos (by positivity : 0 < 1/(2*(m:ℝ)))]
  have hs : 0 ≤ H := zero_le_one.trans hH
  field_simp
  linarith only [sq_nonneg q,hs]

private theorem rightEq (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    response P 1 - response P 1 * ((centered P)ᵀ * centered P) = centered P := by
  have E : G P 1 = 1 - (centered P)ᵀ * centered P := by simp [G,sub_eq_add_neg]
  have hu : IsUnit (G P 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  have e : response P 1 * G P 1 = centered P := by
    rw [response,one_smul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  rwa [E,Matrix.mul_sub,Matrix.mul_one] at e

private theorem rowZero (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) (i : Fin m) :
    ∑ j, response P 1 i j = 0 := by
  let B := centered P
  have z (k) : ∑ j, B k j = 0 := by
    simp [B,centered,sum_sub_distrib,D.row,nsmul_eq_mul,hm.ne']
  have ez : ∑ j, (response P 1 * (Bᵀ * B)) i j = 0 := by
    rw [←Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←Finset.mul_sum,z,mul_zero,sum_const_zero]
  have e : ∑ j, (response P 1 i j - (response P 1 * (Bᵀ * B)) i j) = ∑ j, B i j :=
    congrArg (fun M => ∑ j, M i j) (rightEq D hm hq)
  rwa [sum_sub_distrib,ez,sub_zero,z] at e

private theorem symBoth (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    (centered P * (response P 1)ᵀ)ᵀ = centered P * (response P 1)ᵀ ∧
    ((centered P)ᵀ * response P 1)ᵀ = (centered P)ᵀ * response P 1 := by
  have E : G P 1 = 1 - (centered P)ᵀ * centered P := by simp [G,sub_eq_add_neg]
  have hu : IsUnit (G P 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  have sym : (G P 1)ᵀ = G P 1 := by
    rw [E,transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have inv : ((G P 1)⁻¹)ᵀ = (G P 1)⁻¹ := by rw [transpose_nonsing_inv,sym]
  constructor
  · rw [transpose_mul,transpose_transpose,response,one_smul,transpose_mul,inv,Matrix.mul_assoc]
  · have eq : (centered P)ᵀ * response P 1 = (G P 1)⁻¹ - 1 := by
      rw [response,one_smul,←Matrix.mul_assoc,show (centered P)ᵀ * centered P = 1 - G P 1 by
        rw [E,sub_sub_cancel],Matrix.sub_mul,Matrix.one_mul,Matrix.mul_nonsing_inv _ hu]
    rw [eq,transpose_sub,inv,transpose_one]

/-- Both orientations of the affine cancellation are realized by the
actual response matrix used to differentiate the determinant. -/
theorem coefficients (D : Dense P H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q) :
    ∃ A : Coeff m, (∀ i j, A.X i j = response P 1 i j) ∧ RowLaws P A ∧
      RowLaws (flip P) A.swap ∧ Caps A ((1+H/q+2*(H/q)/q)/m) := by
  let X := response P 1
  have cap : ∀ i j, |X i j| ≤ (H/q)/m := response_bound D hm hH hq
  obtain ⟨a,b,ha,hb,ca,cb⟩ := potentials D hm hH hq X cap
  have rz : ∀ i, ∑ j, X i j = 0 := rowZero D hm hq
  have cz : ∀ i, ∑ j, Xᵀ i j = 0 := response_cols D hm
  obtain ⟨sy,sz⟩ := symBoth D hm hq
  have y := blockSymm P X rz sy
  have tr : centered (flip P) = (centered P)ᵀ := rfl
  have z := blockSymm (flip P) Xᵀ cz (by rw [tr,transpose_transpose]; exact sz)
  have fwd := blockRight (flip P) Xᵀ hm D.row cz (by
    rw [tr,transpose_transpose,transpose_transpose]
    exact response_eq D hm hq)
  have rev := blockRight P X hm D.col rz (by
    have e := congrArg Matrix.transpose (rightEq D hm hq)
    rw [transpose_sub,transpose_mul,transpose_mul,transpose_transpose] at e
    exact e)
  refine ⟨⟨a,b,X,block P X,block (flip P) Xᵀ⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact ⟨D.row,ha,fun i k => sub_sub_cancel _ _,fwd,y,z⟩
  · exact ⟨D.col,hb,fun i k => sub_sub_cancel _ _,rev,z,y⟩
  · have hn := zero_le_one.trans hH
    have bigger : H/q ≤ 1+H/q+2*(H/q)/q := by
      linarith only [show 0 ≤ 2*(H/q)/q by positivity]
    exact ⟨by positivity,ca,cb,fun i j =>
      (cap i j).trans (div_le_div_of_nonneg_right bigger hm.le),
      blockCap hm hH hq D.nn D.row X cap,
      blockCap (P:=flip P) hm hH hq (fun i j => D.nn j i) D.col Xᵀ (fun i j => cap j i)⟩

end Cofactor
end
end PartCoefficients

-- Score.lean
section PartScore
/-! The derivative of the negative log Gram correction coincides
with the first cofactor response summed against the direction of motion. -/

noncomputable section
namespace Terminal.Path
open Finset Matrix Real
variable {m : ℕ}

theorem scoreTrace (U : MatrixW m) (t : ℝ) :
    scoreD U t = t * trace ((G U t)⁻¹ * ((centered U)ᵀ * centered U)) := by
  have E : scoreD U t = trace ((centered U)ᵀ * response U t) := by
    simp only [scoreD,trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    rw [sum_comm]
  rw [E,response,Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_cycle']

theorem logGram (U : MatrixW m) (t : ℝ) (hne : (G U t).det ≠ 0) :
    HasDerivAt (fun s => Real.log (G U s).det / 2) (-scoreD U t) t := by
  have unit := (Matrix.isUnit_iff_isUnit_det (G U t)).mpr (isUnit_iff_ne_zero.mpr hne)
  have J := QD.jacobi ((centered U)ᵀ * centered U) (-(t^2)) unit
  have D : HasDerivAt (fun s : ℝ => -(s^2)) (-(2*t)) t := by
    have D₀ := ((hasDerivAt_id' t).pow 2).neg
    norm_num at D₀
    exact D₀
  have E := (J.comp t D).div_const 2
  rw [scoreTrace]
  unfold G
  convert! E using 1
  ring

theorem positiveG {U : MatrixW m} {H q : ℝ} (D : Dense U H q)
    (hm : 0 < (m:ℝ)) (hq : 0 < q) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < (G U t).det := by
  apply QD.det_pos_of_gap _ hq
  intro x
  let B := centered U
  have eq : ∑ i, x i * ((G U t) *ᵥ x) i =
      (∑ i, (x i)^2) + (-(t^2)) * ∑ i, ((B *ᵥ x) i)^2 := by
    have Q : ∑ i, x i * (Bᵀ *ᵥ (B *ᵥ x)) i = ∑ i, ((B *ᵥ x) i)^2 := by
      change x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) = _
      rw [dotProduct_mulVec,vecMul_transpose]
      simp only [dotProduct,sq]
    rw [G,add_mulVec,one_mulVec,smul_mulVec,←mulVec_mulVec,←Q]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    congr 1
    · simp [sq]
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq]
  have con : (∑ i, ((B *ᵥ x) i)^2) ≤ (1-q) * ∑ j, (x j)^2 := D.contraction hm x
  have small : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have nn : 0 ≤ ∑ i, ((B *ᵥ x) i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [con,mul_le_mul_of_nonneg_right small nn]

end Terminal.Path
end
end PartScore

-- First.lean
section PartFirst
/-! Exact derivative by deleting a factor from each weighted
permutation. This works even at zero entries of the matrix. -/

noncomputable section
namespace Terminal.Path
open Finset Real
variable {m : ℕ}

theorem startPerm (U : MatrixW m) :
    Real.log (perm (blend U 0)) = baseline m := by
  simp [baseline,perm,wt,blend,Fintype.card_perm,nsmul_eq_mul,div_eq_mul_inv]

theorem derivPerm (U : MatrixW m) (t : ℝ) :
    HasDerivAt (fun s => perm (blend U s))
      (∑ i, ∑ j, centered U i j * first (blend U t) i j) t := by
  let term (σ : Equiv.Perm (Fin m)) (i : Fin m) :=
    ∏ k ∈ univ.erase i, blend U t k (σ k)
  have single (σ : Equiv.Perm (Fin m)) : HasDerivAt (fun s => wt (blend U s) σ)
      (∑ i, term σ i * centered U i (σ i)) t := by
    have d (i : Fin m) (_ : i ∈ univ) :
        HasDerivAt (fun s => blend U s i (σ i)) (centered U i (σ i)) t := by
      simpa only [blend,one_mul] using
        ((hasDerivAt_id' t).mul_const (centered U i (σ i))).const_add (1/(m:ℝ))
    exact HasDerivAt.fun_finsetProd (f:=fun i s => blend U s i (σ i)) d
  have H := HasDerivAt.fun_sum (u:=univ) (A:=fun σ s => wt (blend U s) σ)
    (fun σ _ => single σ)
  convert! H using 1
  rw [sum_comm (f:=fun σ i => term σ i * centered U i (σ i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp [mul_ite,term,mul_comm]

theorem logPerm (U : MatrixW m) (t : ℝ) (hne : perm (blend U t) ≠ 0) :
    HasDerivAt (fun s => Real.log (perm (blend U s)))
      (∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) t := by
  have H := (derivPerm U t).log hne
  simpa only [div_eq_mul_inv,←mul_assoc,←sum_mul] using H

end Terminal.Path
end
end PartFirst

-- Endpoint.lean
section PartEndpoint
/-! The distance from the last strictly positive blend to the actual
permanent is controlled by its first minors, including at zero entries. -/

noncomputable section
namespace Terminal.Path
open Finset
variable {m : ℕ}

private lemma product_loss {ι : Type} [DecidableEq ι] (s : Finset ι)
    (P B : ι → ℝ) (nn : ∀ i, 0 ≤ B i) (le : ∀ i, B i ≤ P i) :
    (∏ i ∈ s, P i) - (∏ i ∈ s, B i) ≤
      ∑ i ∈ s, (P i - B i) * ∏ j ∈ s.erase i, P j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have H : (∑ i ∈ s, (P i - B i) * ∏ j ∈ (insert a s).erase i, P j) =
        P a * (∑ i ∈ s, (P i - B i) * ∏ j ∈ s.erase i, P j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have ne : a ≠ i := fun h => ha (h ▸ hi)
      have out : a ∉ s.erase i := fun h => ha (mem_erase.mp h).2
      rw [erase_insert_of_ne ne,prod_insert out,mul_left_comm]
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha,H]
    have prod_le := prod_le_prod₀ (s:=s) (fun i _ => nn i) (fun i _ => le i)
    linarith only [mul_le_mul_of_nonneg_left ih ((nn a).trans (le a)),
      mul_le_mul_of_nonneg_left prod_le (sub_nonneg.mpr (le a))]

lemma first_total (P : MatrixW m) :
    (∑ σ : Equiv.Perm (Fin m), ∑ i, ∏ k ∈ univ.erase i, P k (σ k)) =
      ∑ i, ∑ j, first P i j := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold first
  rw [sum_comm (f := fun j (σ : Equiv.Perm (Fin m)) =>
    if σ i = j then ∏ k ∈ univ.erase i, P k (σ k) else 0)]
  simp

theorem endpoint {U : MatrixW m} {H q : ℝ} (D : Dense U H q) (hm : 3 ≤ (m:ℝ))
    (bound : ∀ i j, first (blend U (stop m)) i j / perm (blend U (stop m)) ≤ 2) :
    (1-2/(m:ℝ))*perm (blend U (stop m)) ≤ perm U := by
  have hp : 0 < (m:ℝ) := by linarith
  have ht : 0 ≤ stop m := by
    rw [stop, sub_nonneg,div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith
  have ht' : stop m ≤ 1 := sub_le_self _ (by positivity)
  let P := blend U (stop m)
  let B : MatrixW m := fun i j => stop m * U i j
  let e := (1-stop m)/(m:ℝ)
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr ht') hp.le
  have nn (i j) : 0 ≤ B i j := mul_nonneg ht (D.nn i j)
  have add (i j) : P i j = e + B i j := blend_eq _ _ _ _
  have small : perm B ≤ perm U := by
    apply sum_le_sum
    intro σ _
    exact prod_le_prod₀ (fun i _ => nn i _) (fun i _ => mul_le_of_le_one_left (D.nn _ _) ht')
  have loss : perm P - perm B ≤ e * ∑ i, ∑ j, first P i j := by
    unfold perm
    rw [← first_total,←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun σ _ => ?_
    have l := product_loss univ (fun i => P i (σ i)) (fun i => B i (σ i))
      (fun i => nn _ _) (fun i => by rw [add]; exact le_add_of_nonneg_left he)
    rw [mul_sum]
    refine l.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [add i (σ i),add_sub_cancel_right]
  have positive : 0 < perm P := pos D hp ht le_rfl
  have total : (∑ i, ∑ j, first P i j) ≤ (m:ℝ)^2 * (2 * perm P) := by
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 2 * perm P :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => (div_le_iff₀ positive).mp (bound i j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have h : e * ((m:ℝ)^2 * (2 * perm P)) = 2/(m:ℝ) * perm P := by
    unfold e stop
    field_simp
    ring
  change (1-2/(m:ℝ))*perm P ≤ perm U
  linarith only [small,loss,mul_le_mul_of_nonneg_left total he,h]

end Terminal.Path
end
end PartEndpoint

-- Interpolate.lean
section PartInterpolate
/-! Only the positive part of the line segment needs a cofactor estimate. -/
noncomputable section
namespace Terminal.Path
open Finset Real Filter
variable {m : ℕ} {U : MatrixW m} {t H q K : ℝ}

structure Local (P : MatrixW m) (K : ℝ) : Prop where
  bound : ∀ i j, first P i j / perm P ≤ 2
  approx : ∃ a b : Fin m → ℝ, ∀ i j,
    |first P i j / perm P - (1 + a i + b j + response P 1 i j)| ≤ K/(m:ℝ)^2

/-- Finite first-minor estimate with a positive entry floor, proved in Control.lean. -/
def PositiveMinors (H q : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ P : MatrixW m, Dense P H q →
    (∀ i j, 1/(m:ℝ)^3 ≤ P i j) → Local P K

lemma pair_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (F : MatrixW m)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |F i j| ≤ b) :
    |∑ i, ∑ j, centered U i j * F i j| ≤ 2*m*b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (massB D hm) hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

lemma drift_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (hk : 0 ≤ K)
    (M : Local (blend U t) K) :
    |(∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) +
        -scoreD U t| ≤ 2*K/m := by
  obtain ⟨a,b,E⟩ := M.approx
  simp only [response_blend] at E
  let R (i j) := first (blend U t) i j / perm (blend U t)
  let F (i j) := R i j - (1 + a i + b j + response U t i j)
  have z (i) : ∑ j, centered U i j = 0 := by
    simp [centered,sum_sub_distrib,D.row,nsmul_eq_mul,hm.ne']
  have z' (j) : ∑ i, centered U i j = 0 := by
    simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']
  have off : ∑ i, ∑ j, centered U i j * (1 + a i + b j) = 0 := by
    simp only [mul_add,mul_one,sum_add_distrib,← sum_mul,z,zero_mul,zero_add]
    rw [sum_comm]
    simp only [← sum_mul,z',zero_mul,sum_const_zero]
  have e : ∑ i, ∑ j, centered U i j * F i j =
      (∑ i, ∑ j, centered U i j * R i j) + -scoreD U t := by
    unfold F
    simp only [mul_sub,sum_sub_distrib]
    simp_rw [mul_add (centered U _ _) (1+_+_) _,sum_add_distrib]
    rw [off,zero_add,sub_eq_add_neg,scoreD]
  change |(∑ i, ∑ j, centered U i j * R i j) + -scoreD U t| ≤ _
  rw [← e]
  exact (pair_bound D hm F (by positivity : 0 ≤ K/(m:ℝ)^2) E).trans_eq (by field_simp)

lemma mean_lower (f d : ℝ → ℝ) (a b L : ℝ) (lt : a < b)
    (diff : ∀ x ∈ Set.Icc a b, HasDerivAt f (d x) x)
    (bound : ∀ x ∈ Set.Icc a b, |d x| ≤ L) :
    f a - L * (b-a) ≤ f b := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d lt
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have g := (abs_le.mp (bound t (Set.Ioo_subset_Icc_self ht))).1
  rw [h] at g
  linarith only [(le_div_iff₀ (sub_pos.mpr lt)).mp g]

theorem integrate (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q)
    (hk : 0 ≤ K) (low : 0 < stop m)
    (M : ∀ t ∈ Set.Icc (0:ℝ) (stop m), Local (blend U t) K) :
    baseline m - 2*K/m ≤ log (perm (blend U (stop m))) + log (G U (stop m)).det/2 := by
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have main := mean_lower
    (fun t => log (perm (blend U t)) + log (G U t).det/2)
    (fun t => (∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) +
      -scoreD U t) 0 (stop m) (2*K/m) low
    (fun t ht => (logPerm U t (pos D hm ht.1 ht.2).ne').add
      (logGram U t (positiveG D hm hq t ⟨ht.1,ht.2.trans high⟩).ne'))
    (fun t ht => drift_bound D hm hk (M t ht))
  have eq : log (G U 0).det = 0 := by simp [G]
  rw [startPerm,eq] at main
  linarith only [main,mul_le_of_le_one_right (by positivity : 0 ≤ 2*K/(m:ℝ)) high]
end Terminal.Path
end
end PartInterpolate

-- RootAverage.lean
section PartRootAverage
/-! Conversion at depth one. Expansion along the row of interest needs
only a comparison among the columns deleted in that row. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path
variable {m : ℕ} {P : MatrixW m} {A : Coeff m}

theorem singletonF (A : Coeff m) (i j : Fin m) :
    F A {i} {j} = 1 + A.a i + A.b j + A.X i j := by
  simp [F,g,pairs,add_assoc]

theorem rowNorm (L : RowLaws P A) (i : Fin m) :
    ∑ j, P i j * F A {i} {j} = 1 := by
  simp only [singletonF,mul_add,mul_one,sum_add_distrib,←sum_mul,L.row,one_mul]
  linarith only [L.affine i]

theorem rootAverage {s : ℝ} (pos : 0 < perm P) (hs : 0 ≤ s) (small : s ≤ 1/10)
    (nn : ∀ i j, 0 ≤ P i j) (X : ∀ i j, A.X i j = response P 1 i j)
    (L : RowLaws P A) (close : ∀ i j, 1/2 ≤ F A {i} {j} ∧ F A {i} {j} ≤ 3/2)
    (cols : ∀ i j l, first P i j / F A {i} {j} ≤ (1+s) * (first P i l / F A {i} {l}))
    (expand : ∀ i, perm P = ∑ j, P i j * first P i j)
    (hpos : ∀ i j, 0 ≤ first P i j) (K : ℝ) (err : 5*s ≤ K/(m:ℝ)^2) :
    Local P K := by
  let R (i j : Fin m) := first P i j / F A {i} {j}
  let w (i j : Fin m) := P i j * F A {i} {j}
  have fp (i j) : 0 < F A {i} {j} := lt_of_lt_of_le (by norm_num) (close i j).1
  have wn (i j) : 0 ≤ w i j := mul_nonneg (nn i j) (fp i j).le
  have avg (i) : ∑ j, w i j * R i j = perm P := by
    rw [expand i]
    exact sum_congr rfl fun j _ => by
      unfold w R
      rw [mul_assoc,mul_div_cancel₀ _ (fp i j).ne']
  have high (i j) : R i j ≤ (1+s)*perm P := by
    calc
      _ = ∑ l, w i l * R i j := by rw [←sum_mul,show ∑ l, w i l = 1 from rowNorm L i,one_mul]
      _ ≤ ∑ l, w i l * ((1+s)*R i l) := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (cols i j l) (wn i l)
      _ = _ := by simp_rw [mul_left_comm (w i _) (1+s),←mul_sum,avg]
  have low (i j) : (1-s)*perm P ≤ R i j := by
    have rev : perm P ≤ (1+s)*R i j := by
      calc
        _ = ∑ l, w i l * R i l := (avg i).symm
        _ ≤ ∑ l, w i l * ((1+s)*R i j) := sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (cols i l j) (wn i l)
        _ = _ := by rw [←sum_mul,show ∑ l, w i l = 1 from rowNorm L i,one_mul]
    refine (mul_le_mul_of_nonneg_left rev (by linarith only [small] : 0 ≤ 1-s)).trans ?_
    have r : 0 ≤ R i j := div_nonneg (hpos i j) (fp i j).le
    linarith only [mul_nonneg (sq_nonneg s) r]
  have upper (i j) : first P i j / perm P ≤ (1+s)*F A {i} {j} := by
    apply (div_le_iff₀ pos).mpr
    exact ((div_le_iff₀ (fp i j)).mp (high i j)).trans_eq (by ring)
  have lower (i j) : (1-s)*F A {i} {j} ≤ first P i j / perm P := by
    apply (le_div_iff₀ pos).mpr
    exact le_trans (le_of_eq (by ring)) ((le_div_iff₀ (fp i j)).mp (low i j))
  constructor
  · intro i j
    refine (upper i j).trans ?_
    have h := mul_le_mul_of_nonneg_left (close i j).2 (by positivity : 0 ≤ 1+s)
    linarith only [h,small]
  · refine ⟨A.a,A.b,fun i j => ?_⟩
    rw [←X i j, ←singletonF A i j,abs_le]
    have h := mul_le_mul_of_nonneg_left (close i j).2 hs
    constructor <;> linarith only [upper i j, lower i j, h,err,hs]

end Cofactor
end
end PartRootAverage

-- Minors.lean
section PartMinors
/-! Complementary permanents by uniform extension of a partial permutation.
Each live assignment is represented once for each bijection on the deleted
sets. The proofs below use permutation symmetry and allow zeros. -/

noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

def aligned (I J : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i, i ∈ I ↔ σ i ∈ J

open scoped Classical in
def extended (P : MatrixW m) (I J : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : ℝ :=
  if aligned I J σ then ∏ k ∈ Iᶜ, P k (σ k) else 0

def minor (P : MatrixW m) (I J : Finset (Fin m)) : ℝ :=
  (∑ σ, extended P I J σ) / (I.card.factorial : ℝ)

theorem minor_nn (P : MatrixW m) (nn : ∀ i j, 0 ≤ P i j) (I J : Finset (Fin m)) :
    0 ≤ minor P I J := by
  classical
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro σ _
  unfold extended
  exact ite_nonneg (prod_nonneg fun k _ => nn k _) le_rfl

theorem minor_empty (P : MatrixW m) : minor P ∅ ∅ = perm P := by
  simp [minor,extended,aligned,perm,wt]

theorem minor_single (P : MatrixW m) (i j : Fin m) :
    minor P {i} {j} = Terminal.Path.first P i j := by
  have cmp (σ : Equiv.Perm (Fin m)) : aligned {i} {j} σ ↔ σ i = j := by
    constructor
    · exact fun h => mem_singleton.mp ((h i).mp (mem_singleton_self _))
    · intro he k
      simp only [mem_singleton,←he,σ.injective.eq_iff]
  have E : ({i} : Finset (Fin m))ᶜ = univ.erase i := by ext; simp
  simp [minor,extended,cmp,E,Terminal.Path.first]

variable {I J : Finset (Fin m)} {i j : Fin m}

/-- Sum over all extensions prescribing one value of the permutation. -/
private def part (P : MatrixW m) (I J : Finset (Fin m)) (i j : Fin m) :=
  ∑ σ : Equiv.Perm (Fin m), if σ i = j then extended P I J σ else 0

private lemma part_eq (P : MatrixW m) (I : Finset (Fin m)) (i : Fin m)
    {k : Fin m} (hj : j ∈ J) (hk : k ∈ J) :
    part P I J i j = part P I J i k := by
  let e := Equiv.mulLeft (Equiv.swap j k)
  unfold part
  rw [← Equiv.sum_comp e (fun σ => if σ i = k then extended P I J σ else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have h (x) : (e σ) x = Equiv.swap j k (σ x) := rfl
  have cmp : aligned I J (e σ) ↔ aligned I J σ := by
    have same (x : Fin m) : Equiv.swap j k x ∈ J ↔ x ∈ J := by
      by_cases a : x = j
      · simp [a,hj,hk]
      by_cases b : x = k
      · simp [b,hj,hk]
      rw [Equiv.swap_apply_of_ne_of_ne a b]
    simp only [aligned,h,same]
  have hv : extended P I J (e σ) = extended P I J σ := by
    by_cases H : aligned I J σ
    · rw [extended,extended,if_pos (cmp.mpr H),if_pos H]
      apply prod_congr rfl
      intro x hx
      have off : σ x ∉ J := fun HJ => (mem_compl.mp hx) ((H x).mpr HJ)
      have ne : σ x ≠ j := by rintro ee; exact off (ee ▸ hj)
      have ne' : σ x ≠ k := by rintro ee; exact off (ee ▸ hk)
      rw [h,Equiv.swap_apply_of_ne_of_ne ne ne']
    · rw [extended,extended,if_neg (mt cmp.mp H),if_neg H]
  simp only [hv,h,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]

private lemma partition (P : MatrixW m) (I J S : Finset (Fin m)) (i : Fin m)
    (ok : ∀ σ, aligned I J σ → σ i ∈ S) :
    (∑ σ, extended P I J σ) = ∑ j ∈ S, part P I J i j := by
  unfold part
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq]
  by_cases h : aligned I J σ
  · rw [if_pos (ok σ h)]
  · simp [extended,h]

private lemma part_delete (P : MatrixW m) (hi : i ∉ I) (hj : j ∉ J) :
    part P I J i j = P i j * part P (insert i I) (insert j J) i j := by
  rw [part,part,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ i = j
  · rw [if_pos h,if_pos h]
    have cmp : aligned (insert i I) (insert j J) σ ↔ aligned I J σ := by
      have claim (x : Fin m) : (x ∈ insert i I ↔ σ x ∈ insert j J) ↔ (x ∈ I ↔ σ x ∈ J) := by
        by_cases hx : x = i
        · simp [hx,h,hi,hj]
        · simp only [mem_insert,←h,σ.injective.eq_iff,hx,false_or]
      simp only [aligned,claim]
    by_cases H : aligned I J σ
    · rw [extended,extended,if_pos H,if_pos (cmp.mpr H),compl_insert,← h]
      exact (mul_prod_erase _ (fun k => P k (σ k)) (mem_compl.mpr hi)).symm
    · rw [extended,extended,if_neg H,if_neg (mt cmp.mp H),mul_zero]
  · rw [if_neg h,if_neg h,mul_zero]

private lemma minor_step (P : MatrixW m) (eq : I.card = J.card)
    (hi : i ∉ I) (hj : j ∉ J) :
    minor P (insert i I) (insert j J) =
      part P (insert i I) (insert j J) i j / (I.card.factorial : ℝ) := by
  let I' := insert i I
  let J' := insert j J
  have H := partition P I' J' J' i (fun σ h => (h i).mp (mem_insert_self _ _))
  have C : (∑ k ∈ J', part P I' J' i k) = ∑ _k ∈ J', part P I' J' i j :=
    sum_congr rfl fun _ hk => part_eq P I' i hk (mem_insert_self _ _)
  rw [C,sum_const,nsmul_eq_mul] at H
  unfold minor
  rw [H,card_insert_of_notMem hi,Nat.factorial_succ]
  rw [show J'.card = I.card+1 by rw [eq]; exact card_insert_of_notMem hj]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

theorem minor_row (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card)
    {i : Fin m} (hi : i ∉ I) :
    minor P I J = ∑ j ∈ Jᶜ, P i j * minor P (insert i I) (insert j J) := by
  have H := partition P I J Jᶜ i (fun σ h => mem_compl.mpr (mt (h i).mpr hi))
  rw [minor,H,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [part_delete P hi (mem_compl.mp hj),minor_step P eq hi (mem_compl.mp hj),
    div_eq_mul_inv,mul_assoc]

/-- Transposition, with equal deletion cardinalities for the normalization. -/
theorem minor_transpose (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card) :
    minor P I J = minor (fun x y => P y x) J I := by
  rw [minor,minor,eq]
  congr 1
  let e := Equiv.symmEquiv (Fin m) (Fin m)
  rw [← Equiv.sum_comp e (extended (fun x y => P y x) J I)]
  refine sum_congr rfl fun σ _ => ?_
  have cmp : aligned J I σ.symm ↔ aligned I J σ := by
    constructor
    · intro h x
      simpa only [Equiv.symm_apply_apply] using (h (σ x)).symm
    · intro h x
      simpa only [Equiv.apply_symm_apply] using (h (σ.symm x)).symm
  change extended P I J σ = extended (fun x y => P y x) J I σ.symm
  by_cases h : aligned I J σ
  · rw [extended,extended,if_pos h,if_pos (cmp.mpr h)]
    apply prod_bij' (fun x _ => σ x) (fun y _ => σ.symm y)
    · exact fun x hx => mem_compl.mpr (mt (h x).mpr (mem_compl.mp hx))
    · exact fun y hy => mem_compl.mpr (mt ((cmp.mpr h) y).mpr (mem_compl.mp hy))
    · exact fun x _ => σ.symm_apply_apply x
    · exact fun y _ => σ.apply_symm_apply y
    · intro x _
      rw [σ.symm_apply_apply]
  · rw [extended,extended,if_neg h,if_neg (mt cmp.mp h)]

theorem minor_col (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card)
    {j : Fin m} (hj : j ∉ J) :
    minor P I J = ∑ i ∈ Iᶜ, P i j * minor P (insert i I) (insert j J) := by
  rw [minor_transpose P eq,minor_row _ eq.symm hj]
  refine sum_congr rfl fun i hi => ?_
  have step : (insert i I).card = (insert j J).card := by
    rw [card_insert_of_notMem (mem_compl.mp hi),card_insert_of_notMem hj,eq]
  rw [minor_transpose P step]

end Cofactor
end
end PartMinors

-- FromAdjacent.lean
section PartFromAdjacent
/-! Specialization to actual complementary permanents.
Adjacent columns at depth one suffice for the local estimate. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path
variable {m : ℕ} {P : MatrixW m} {A : Coeff m}

theorem orientations {C q B : ℝ} (D : Dense P C q) (floor : ∀ i j, 1/(m:ℝ)^3 ≤ P i j)
    (L : RowLaws P A) (L' : RowLaws (flip P) A.swap) (Bnd : Caps A (B/m)) :
    Oriented (Cofactor.minor P) P A C B ∧
      Oriented (rev (Cofactor.minor P)) (flip P) A.swap C B := by
  constructor
  · exact ⟨minor_nn P D.nn,fun {_ _} h {_} hi => minor_row P h hi, floor,D.cap,L,Bnd⟩
  · exact ⟨fun I J => minor_nn P D.nn J I,fun {_ _} h {_} hi => minor_col P h.symm hi,
      fun i j => floor j i,fun i j => D.cap j i,L',
      ⟨Bnd.nn,Bnd.b,Bnd.a,fun i j => Bnd.X j i,Bnd.Z,Bnd.Y⟩⟩

theorem fromAdjacent {s : ℝ} (pos : 0 < perm P) (hs : 0 ≤ s) (small : s ≤ 1/10)
    (nn : ∀ i j, 0 ≤ P i j) (X : ∀ i j, A.X i j = response P 1 i j)
    (L : RowLaws P A) (close : ∀ i j, 1/2 ≤ F A {i} {j} ∧ F A {i} {j} ≤ 3/2)
    (cols : Adj (rev (Cofactor.minor P)) A.swap 1 s)
    (K : ℝ) (err : 5*s ≤ K/(m:ℝ)^2) : Local P K := by
  refine rootAverage pos hs small nn X L close ?_ ?_ ?_ K err
  · intro i j l
    have H := cols ∅ {i} rfl (card_singleton _) j (notMem_empty _) l (notMem_empty _)
    simpa only [rev,insert_empty_eq,minor_single,F,swap_g] using H
  · intro i
    have H := minor_row P (I:=∅) (J:=∅) rfl (notMem_empty i)
    simpa only [minor_empty,compl_empty,insert_empty_eq,minor_single] using H
  · intro i j
    rw [←minor_single]
    exact minor_nn P nn _ _

end Cofactor
end
end PartFromAdjacent

-- FloorTransfer.lean
section PartFloorTransfer
/-! A uniform cofactor estimate only on strictly positive matrices would
supply the permanent bound, even for supports with many missing entries. -/
noncomputable section
namespace Terminal.Path
open Finset Real Filter
variable {m : ℕ} {U : MatrixW m} {t H q K : ℝ}

theorem end_det (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (low : 0 < stop m) :
    log (G U (stop m)).det/2 - 2*(H/q)/(m:ℝ)^2 ≤ log (gramDet U)/2 := by
  have high : stop m < 1 := sub_lt_self _ (by positivity)
  have incl (t : ℝ) (ht : t ∈ Set.Icc (stop m) 1) : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨low.le.trans ht.1,ht.2⟩
  have d (t) (ht : t ∈ Set.Icc (stop m) 1) : |-scoreD U t| ≤ 2*(H/q) := by
    have B := on_segment D hm hH hq' (incl t ht)
    have X := response_bound B hm hH hq
    simp only [response_blend] at X
    rw [abs_neg]
    have hpos : 0 ≤ H := by linarith
    exact (pair_bound D hm _ (by positivity : 0 ≤ (H/q)/m) X).trans_eq (by field_simp)
  have E := mean_lower (fun t => log (G U t).det/2) (fun t => -scoreD U t) _ _ _ high
    (fun t ht => logGram U t (positiveG D hm hq t (incl t ht)).ne') d
  rw [show G U 1 = 1 - (centered U).transpose * centered U by simp [G,sub_eq_add_neg],
    show 1 - stop m = 1/(m:ℝ)^2 by unfold stop; ring] at E
  simpa only [gramDet,←mul_div_assoc,mul_one] using E

lemma last_log (hm : 4 ≤ (m:ℝ)) :
    -(4/(m:ℝ)) ≤ log (1-2/(m:ℝ)) := by
  have h : 0 < (m:ℝ) := by linarith
  have v : 2/(m:ℝ) ≤ 1/2 := by rw [div_le_iff₀ h];linarith
  have p : 0 < 1-2/(m:ℝ) := by linarith
  have r := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at r
  have s : (1-2/(m:ℝ))⁻¹ ≤ 1+4/(m:ℝ) := by
    rw [inv_le_iff_one_le_mul₀ p]
    field_simp
    linarith
  linarith only [s,r]

theorem finite_floor (D : Dense U H q) (hm : 4 ≤ (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : 0 ≤ K)
    (minors : ∀ P : MatrixW m, Dense P H q → (∀ i j, 1/(m:ℝ)^3 ≤ P i j) → Local P K) :
    exp (baseline m - log (gramDet U)/2 - (2*K+4+2*(H/q))/m) ≤ perm U := by
  have hp : 0 < (m:ℝ) := by linarith
  have low : 0 < stop m := by
    rw [stop, sub_pos,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have M (t) (ht : t ∈ Set.Icc (0:ℝ) (stop m)) : Local (blend U t) K := by
    apply minors _ (on_segment D hp hH hq' ⟨ht.1,ht.2.trans high⟩)
    intro i j
    rw [blend_eq]
    have b : 1/(m:ℝ)^2 ≤ 1-t := by unfold stop at ht; linarith only [ht.2]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht.1 (D.nn i j)))
    rw [show 1/(m:ℝ)^3 = 1/(m:ℝ)^2/m by ring]
    exact div_le_div_of_nonneg_right b hp.le
  have endp := endpoint D (by linarith only [hm]) (M (stop m) ⟨low.le,le_rfl⟩).bound
  have pp := pos D hp low.le (le_refl (stop m))
  have p : 0 < 1-2/(m:ℝ) := by rw [sub_pos, div_lt_iff₀ hp]; linarith
  refine le_trans ?_ endp
  rw [← log_le_log_iff (exp_pos _) (mul_pos p pp),log_exp,log_mul p.ne' pp.ne']
  have r := integrate D hp hq hk low M
  have s := end_det D hp hH hq hq' low
  have hh : 0 ≤ H := by linarith
  have cmp := div_le_div_of_nonneg_left (show 0 ≤ 2*(H/q) by positivity) hp
    (by nlinarith : (m:ℝ) ≤ (m:ℝ)^2)
  rw [add_div,add_div]
  linarith only [r,s,cmp,last_log hm]

end Terminal.Path
end
end PartFloorTransfer

-- Control.lean
section PartControl
/-! No boundary control on minors is assumed. The estimates are proved
from the cap, row Gram lower bound and a small positive entry floor. -/
noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path Filter
variable {m : ℕ} {M : MinFun m} {P : MatrixW m} {A : Coeff m} {C B δ η : ℝ}

def Guard (M : MinFun m) (A : Coeff m) (δ : ℝ) (r : ℕ) (x : ℝ) : Prop :=
  1 ≤ r → (r:ℝ)^2 ≤ δ*m → Adj M A r x

lemma monoGuard (O : Oriented M P A C B) (W : Window C B δ η) (hm : 0 < (m:ℝ))
    (r : ℕ) (x y : ℝ) (p : Guard M A δ r x) (le : x ≤ y) : Guard M A δ r y := by
  intro lo win I J hr hj i hi l hl
  have eq : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,hr,hj]
  have clam := W.clamp hm O.bound eq (by omega) (by rwa [hj])
  exact (p lo win I J hr hj i hi l hl).trans (mul_le_mul_of_nonneg_right
    (by linarith only [le]) (div_nonneg (O.positive _ _) (by linarith only [clam.1])))

theorem control (O : Oriented M P A C B) (T : Oriented (rev M) (flip P) A.swap C B)
    (W : Window C B δ η) (hm : 0 < (m:ℝ)) (hw : 1 ≤ δ*m) (s : Share P δ η) :
    PropControl (Guard M A δ) (Guard (rev M) A.swap δ) m δ η C (64*C*B) := by
  have c := W.cap
  have b := W.bound
  refine ⟨hm,hw,W.widthOne,W.mixing,W.upper,zero_le_one.trans c,
    by have h := zero_le_one.trans c; positivity,?_,?_,monoGuard O W hm,monoGuard T W hm⟩
  · intro r hr he
    exact ⟨fun _ _ => O.crude W hm hr he,fun _ _ => T.crude W hm hr he⟩
  · intro r hr next x y hx hy R S
    have ne : ((r+1:ℕ):ℝ)^2 ≤ δ*m := by rw [Nat.cast_add,Nat.cast_one];exact next
    have r' := R (by omega) ne
    have s' := S (by omega) ne
    refine ⟨fun _ _ => O.step W hm hr next s W.upper hy s',?_⟩
    intro _ _
    have revR : Adj (rev (rev M)) A.swap.swap (r+1) x := r'
    have h := T.step W hm hr next (share_zero T.nn) zero_le_one hx revR
    rw [sub_zero,mul_one] at h
    exact h

theorem positiveMinors {q : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) :
    PositiveMinors C q := by
  have hc := zero_lt_one.trans_le hC
  let B := 1+C/q+2*(C/q)/q
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨δ,H,A,W,loss,hH,shift,ha,cost,boundary⟩ := choose_window hC hq hq1 hb
  have hp := zero_lt_one.trans_le hH
  let K := 5*(A*(1+H)^8)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_ready (H:=H) (A:=A) W.width] with m good
  obtain ⟨hm,hw,hsmall⟩ := good
  intro P D floor
  obtain ⟨Z,hx,L,L',cap⟩ := coefficients D hm hC hq
  obtain ⟨O,T⟩ := orientations D floor L L' cap
  have F := control O T W hm hw (share_pos D hm hc loss)
  have cols := (F.first hH shift ha cost boundary).2 le_rfl (by simpa using hw)
  have pos : 0 < perm P := sum_pos (fun σ _ => prod_pos fun i _ =>
    lt_of_lt_of_le (by positivity) (floor i (σ i))) univ_nonempty
  have cl (i j : Fin m) : 1/2 ≤ Cofactor.F Z {i} {j} ∧ Cofactor.F Z {i} {j} ≤ 3/2 :=
    W.clamp hm cap (by simp) (by simp) (by simpa using hw)
  exact fromAdjacent pos (by positivity) hsmall D.nn hx L cl cols K (by unfold K; exact le_of_eq (by ring))

end Cofactor
end
end PartControl

-- Uniform.lean
section PartUniform
noncomputable section
namespace Terminal.Path
open Filter Real

theorem uniformPermanent {H q : ℝ} (hH : 1 ≤ H) (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ U : MatrixW m, Dense U H q →
    0 < perm U ∧ 0 < gramDet U ∧
    log ((m.factorial:ℝ)/(m:ℝ)^m) - log (gramDet U)/2 - log (perm U) ≤ K/m := by
  obtain ⟨K,hK,g⟩ := _root_.Cofactor.positiveMinors hH hq hq'
  have hp : 0 < H := zero_lt_one.trans_le hH
  refine ⟨2*K+4+2*(H/q),by positivity,?_⟩
  filter_upwards [g,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 4)] with m M hm
  intro U D
  have L := finite_floor D hm hH hq hq' hK M
  have P := (exp_pos _).trans_le L
  have bound := log_le_log (exp_pos _) L
  rw [log_exp] at bound
  refine ⟨P,D.positive (by linarith only [hm]) hq,?_⟩
  unfold baseline at bound
  linarith only [bound]
end Terminal.Path
end
end PartUniform

-- SmallLoss.lean
section PartSmallLoss
noncomputable section
namespace QD.Queens.Frame
open Filter Finset Real Terminal

theorem terminalSmallLoss {C c δ k : ℝ} (hc : 1 ≤ C) (hlo : 0 < c)
    (hk : 0 < k) (hcap : k*c^2/4 ≤ 1) (τ : ℝ) (hp : 0 < τ) :
    ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (f : Frame n), f.m = m →
      f.atLevel C c δ k → conflicts f.T = ∅ → exp (-τ) ≤ f.ratio := by
  obtain ⟨K,_,uniform⟩ := Terminal.Path.uniformPermanent (show 1 ≤ 2*C by linarith)
    (by positivity : 0 < k*c^2/4) hcap
  have E (a : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop a)
  filter_upwards [uniform,E (cutoffDet C c δ k),E ((fitCost C c δ k + K)/τ),
    E (allowanceCoeff C c k)] with m h big enough large
  intro n f eq A clear
  subst m
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one (Margins.regular A).size
  have small : allowanceCoeff C c k/f.m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith only [(max_le_iff.mp (max_le_iff.mp big).2).1]
  have paid : fitCost C c δ k/f.m + K/f.m ≤ τ := by
    rw [← add_div,div_le_iff₀ hm,mul_comm τ]
    exact (div_le_iff₀ hp).mp enough
  refine BaseEstimate.bound (C:=C) (c:=c) (k:=k) (τ:=τ) ?_ A clear large
  intro r u hr hu U N
  obtain ⟨pos,_,bound⟩ := h U (dense A r u hr hu U N small)
  have terminal := terminalFit A clear r u hr hu U N big
  rw [← exp_log pos,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [terminal,paid,bound]

end QD.Queens.Frame
end
end PartSmallLoss

-- Uniform
/-!
The deletion estimate on all sufficiently large boards. Adapted from
open-math-agents PR 407593, proofs/oeis-a000170.lean, sections Scale,
Start, Transfer and SmallLoss. With r the integer twelfth root, the cutoff
is still r². The increasing prefactors use n ≤ (2r)^12. The conflict
term instead uses r^12 ≤ n after cancelling three powers of n.
-/

noncomputable section
namespace QD.Queens
open Filter Real
open scoped Topology

theorem scaleDecayAll (A B G H : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Tendsto (fun r : ℕ =>
      12*(2*(r:ℝ))^12*exp (A - (r:ℝ)*ε) + (2*(r:ℝ))^24*exp (B - (r:ℝ)*η) +
      2*exp G/(r:ℝ)^4 + H/(r:ℝ)^2) atTop (𝓝 0) := by
  have h1 := ((polyExpDecay 12 A hε).const_mul ((2:ℝ)^12)).const_mul 12
  have h2 := (polyExpDecay 24 B hη).const_mul ((2:ℝ)^24)
  have h3 : Tendsto (fun r : ℕ => 2*exp G/(r:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (n:=4) (by decide)).comp tendsto_natCast_atTop_atTop)
  have h4 : Tendsto (fun r : ℕ => H/(r:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (n:=2) (by decide)).comp tendsto_natCast_atTop_atTop)
  simpa only [mul_pow,mul_zero,add_zero,←mul_assoc] using (((h1.add h2).add h3).add h4)

theorem conflictScaleAll {G r n : ℝ} (hG : 0 ≤ G) (hr : 1 ≤ r) (hn : r^12 ≤ n) :
    2*n^3 * exp (G/r^2) * (r^2/n)^4 ≤ 2*exp G / r^4 := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have eh : exp (G/r^2) ≤ exp G :=
    exp_le_exp.mpr (div_le_self hG (one_le_pow₀ hr))
  calc
    _ ≤ 2*n^3 * exp G * (r^2/n)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eh (by positivity)) (by positivity)
    _ = 2*exp G*r^8 / n := by field_simp
    _ ≤ 2*exp G*r^8 / r^12 := div_le_div_of_nonneg_left (by positivity) (by positivity) hn
    _ = _ := by field_simp

namespace Plan
open Finset QD.Queens.Frame OMA.S_oeis_a000170

theorem initialCostAll {p : Plan} (ready : p.Ready)
    {n r : ℕ} (lo : r^12 ≤ n) (hi : n < (r+1)^12) (hr : 1 ≤ r)
    (low : p.L = r^2) (tilt : p.b = (r:ℝ)) {v : ℝ} (rate : p.V = v*(r:ℝ)^2)
    {f : Frame n} {C₀ c₀ δ₀ κ₀ t₀ : ℝ}
    (A : f.atLevel C₀ c₀ δ₀ κ₀) (full : f.T = univ) (m : f.m = n)
    (hs : f.bounds t₀) :
    p.cost f + p.D/(r:ℝ)^2 ≤
      12*(2*(r:ℝ))^12*exp (v-(r:ℝ)*(p.t-t₀)) +
      (2*(r:ℝ))^24*exp (v-(r:ℝ)*(δ₀^4-p.k)) +
      2*exp (conflictCost p.C)/(r:ℝ)^4 + p.D/(r:ℝ)^2 := by
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have ns : (n:ℝ) ≤ (2*(r:ℝ))^12 := by
    exact_mod_cast hi.le.trans (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 12)
  have ls : (p.L:ℝ) = (r:ℝ)^2 := by exact_mod_cast low
  have vs : p.V/(p.L:ℝ) = v := by rw [rate,ls]; field_simp
  have card : (Fintype.card (Label n):ℝ) * 2 ≤ 12*(2*(r:ℝ))^12 := by
    have hn : Fintype.card (Label n) * 2 ≤ 12*n := by
      simp only [Label,Fintype.card_sum,Fintype.card_fin]
      omega
    exact le_trans (by exact_mod_cast hn) (mul_le_mul_of_nonneg_left ns (by norm_num))
  unfold cost
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · have st := Frame.levels_start (L:=(p.L:ℝ)) (t:=p.t) hs ready.hb ready.hv
    rw [vs,tilt,show v+(r:ℝ)*(t₀-p.t) = v-(r:ℝ)*(p.t-t₀) by ring] at st
    rw [tilt]
    exact st.trans (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  · have st := Frame.pairs_initial (L:=(p.L:ℝ)) (κ:=p.k) A full m ready.hb ready.hv
    rw [vs,tilt,show v+(r:ℝ)*(p.k-δ₀^4) = v-(r:ℝ)*(δ₀^4-p.k) by ring] at st
    have ns2 : (n:ℝ)^2 ≤ (2*(r:ℝ))^24 := by
      rw [show (24:ℕ) = 12*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) ns 2
    rw [tilt]
    exact st.trans (mul_le_mul_of_nonneg_right ns2 (exp_pos _).le)
  · have hg : 0 ≤ conflictCost p.C := by unfold conflictCost C; positivity
    have cnt : ((conflicts f.T).card:ℝ) ≤ 2*(n:ℝ)^3 := by
      exact_mod_cast conflicts_card f.T
    have al : allowance (p.L:ℝ) (conflictCost p.C) f.m ≤ conflictCost p.C/(r:ℝ)^2 := by
      rw [allowance,ls,mul_sub,←mul_div_assoc,←mul_div_assoc,mul_one]
      exact sub_le_self _ (by positivity)
    have hpos := exp_pos (allowance (p.L:ℝ) (conflictCost p.C) f.m)
    unfold conflictPenalty
    rw [mul_comm _ ((conflicts f.T).card:ℝ),← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul cnt (Real.exp_le_exp.mpr al) hpos.le (by positivity)) (by positivity)) ?_
    rw [ls,m]
    exact conflictScaleAll hg hr1 (by exact_mod_cast lo)

variable {t₀ t k ε : ℝ}

theorem costSmallAll (h₀ : 0 < t₀) (ht : t₀ < t) (hk : 0 < k) (hm : k < exp (-t₀)^4)
    (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, (schedule t k r).Ready ∧
      ∀ n : ℕ, r^12 ≤ n → n < (r+1)^12 → ∀ f : Frame n, Full f t₀ →
        (schedule t k r).cost f + (schedule t k r).D/(r:ℝ)^2 ≤ ε := by
  have H := scaleDecayAll (rate t k) (rate t k) (conflictCost (base t k).C) (base t k).D
    (sub_pos.mpr ht) (sub_pos.mpr hm)
  filter_upwards [scheduled (h₀.trans ht) hk, eventually_ge_atTop 1,H.eventually_le_const he]
    with r hr h1 hsmall
  refine ⟨hr,fun n lo hi f hf => ?_⟩
  exact (initialCostAll hr lo hi h1 rfl rfl (v:=rate t k) rfl
    (hf.start h₀) hf.full hf.size hf.bounds).trans hsmall

theorem fullLowerAll (h₀ : 0 < t₀) (ht : t₀ < t) (hk : 0 < k) (hm : k < exp (-t₀)^4)
    (he : 0 < ε) (hs : ε ≤ 1/2) (τ : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, r^12 ≤ n → n < (r+1)^12 →
      (schedule t k r).terminal n τ → ∀ f : Frame n, Full f t₀ →
        0 < a n ∧ f.fit - (τ+5*ε) - log (Nat.factorial n) ≤ Cloitre.u n := by
  filter_upwards [costSmallAll h₀ ht hk hm he,eventually_ge_atTop 1] with r rr hr
  intro n lo hi endgame f hf
  have hl : (schedule t k r).L ≤ f.m := by
    rw [hf.size]
    exact (Nat.pow_le_pow_right hr (by decide : 2 ≤ 12)).trans lo
  have hh : (schedule t k r).cost f + (schedule t k r).D/(schedule t k r).L ≤ ε := by
    rw [show (schedule t k r).L = r^2 from rfl, Nat.cast_pow]
    exact rr.2 n lo hi f hf
  have H := ratioLower rr.1 endgame hf.valid hl hs hh
  rw [Frame.ratio,hf.full,hf.size,count_univ,le_div_iff₀ (exp_pos _)] at H
  change exp (-(τ+5*ε)) * exp f.fit ≤ (a n : ℝ) at H
  rw [←exp_add] at H
  have pos := (exp_pos _).trans_le H
  refine ⟨Nat.cast_pos.mp pos,?_⟩
  have hh' := log_le_log (exp_pos _) H
  rw [log_exp] at hh'
  rw [Cloitre.u,log_div pos.ne' (by positivity)]
  linarith only [hh']

end Plan
end QD.Queens

namespace Cloitre
open OMA.S_oeis_a000170 Filter Real QD.Queens QD.Queens.Plan

theorem intervalCover {P : ℕ → Prop}
    (h : ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, r^12 ≤ n → n < (r+1)^12 → P n) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (R^12)] with n hn
  have hz : (12:ℕ) ≠ 0 := by decide
  exact hR (Nat.nthRoot 12 n) ((Nat.le_nthRoot_iff hz).2 hn) n
    (Nat.pow_nthRoot_le (.inl hz)) (Nat.lt_pow_nthRoot_add_one hz n)

theorem fittedAll {t₀ : ℝ} (ht : 0 < t₀) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Frame n, Full f t₀ →
      0 < a n ∧ f.fit - ε - log (Nat.factorial n) ≤ u n := by
  let k := exp (-t₀)^4/2
  have hk : 0 < k := by unfold k; positivity
  have strict : k < exp (-t₀)^4 := half_lt_self (by positivity)
  have top : Tendsto (fun r : ℕ => r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ r^2 by nlinarith [Nat.zero_le r]) tendsto_id
  have cap : k*exp (-(4*(t₀+1)))^2/4 ≤ 1 := by
    have e := exp_le_one_iff.mpr (by linarith : -t₀ ≤ 0)
    have e' := exp_le_one_iff.mpr (by linarith : -(4*(t₀+1)) ≤ 0)
    have x := mul_le_mul (strict.le.trans (pow_le_one₀ (exp_pos _).le e))
      (show exp (-(4*(t₀+1)))^2 ≤ 1 from pow_le_one₀ (exp_pos _).le e') (by positivity) zero_le_one
    linarith only [x]
  have E := Frame.terminalSmallLoss (C:=exp (4*(t₀+1))) (c:=exp (-(4*(t₀+1))))
    (δ:=exp (-(t₀+1))) (k:=k) (one_le_exp_iff.mpr (by linarith)) (by positivity)
    hk cap (ε/2) (by positivity)
  let a₀ := min (ε/10) (1/2)
  have small : a₀ ≤ ε/10 := min_le_left _ _
  have F := fullLowerAll ht (show t₀ < t₀+1 by linarith) hk strict
    (show 0 < a₀ by unfold a₀; positivity) (min_le_right _ _) (ε/2)
  apply intervalCover
  filter_upwards [top.eventually E,F] with r B main
  intro n lo hi f h
  have endgame : (schedule (t₀+1) k r).terminal n (ε/2) :=
    fun f A eq clear => B _ f eq A clear
  obtain ⟨pos,low⟩ := main n lo hi endgame f h
  exact ⟨pos,by linarith only [low,small]⟩

end Cloitre
end

-- Fit
-- Sharp.lean
section PartSharp
/-!
Scalar bound for the truncated projection in C2, p. 3.
Use reflection on the shorter half of the board and a single square.
-/

noncomputable section
namespace CloitreSharp
open Finset

def x (n i : ℕ) : ℝ := (i : ℝ) - ((n : ℝ) - 1) / 2

def sqSum (h : ℕ) : ℝ := ∑ j ∈ range h, ((j : ℝ) + 1)^2

def d (n i : ℕ) := sqSum (max i (n - 1 - i))

theorem sqSum_eval (h : ℕ) :
    6 * sqSum h = (h : ℝ) * (h + 1) * (2 * h + 1) := by
  induction h with
  | zero => simp [sqSum]
  | succ h ih =>
    unfold sqSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem sqSum_total (n : ℕ) :
    12 * ∑ i ∈ range n, sqSum i = (n : ℝ)^2 * (n^2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [sqSum_eval n]

theorem d_pos {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 0 < d n i := by
  let h := max i (n - 1 - i)
  have hh : 0 < h := by unfold h; omega
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp' : 0 < (h : ℝ) * (h + 1) * (2 * h + 1) := by positivity
  change 0 < sqSum h
  linarith [sqSum_eval h]

theorem x_prefix (n k : ℕ) :
    2 * ∑ i ∈ range k, x n i = (k : ℝ) * (k - (n : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    unfold x at ih ⊢
    linarith

/-- The first k costs telescope after reflecting the index. -/
theorem d_half_eval {n k : ℕ} (hk : k ≤ n/2) :
    12 * ∑ i ∈ range k, d n i =
      (n : ℝ)^2 * (n^2 - 1) - (n - (k : ℝ))^2 * ((n - (k : ℝ))^2 - 1) := by
  have he : ∑ i ∈ range k, d n i = ∑ i ∈ range k, sqSum (n-1-i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [d, max_eq_right (by omega : i ≤ n-1-i)]
  have he' : ∑ i ∈ range k, sqSum (n-1-i) = ∑ i ∈ range k, sqSum (n-k+i) := by
    rw [← sum_range_reflect (fun i => sqSum (n-k+i)) k]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n-k+(k-1-i) = n-1-i by omega]
  rw [he, he']
  have ht := sum_range_add sqSum (n-k) k
  rw [Nat.sub_add_cancel (by omega : k ≤ n)] at ht
  have hm := sqSum_total (n-k)
  rw [Nat.cast_sub (by omega : k ≤ n)] at hm
  linarith [sqSum_total n]

theorem d_half (n : ℕ) :
    4 * ∑ i ∈ range (n/2), d n i ≤
      5 * (((n/2 : ℕ) : ℝ) * (n-((n/2 : ℕ) : ℝ)))^2 := by
  have h := d_half_eval (n := n) (k := n/2) le_rfl
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · have hh : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by
      exact_mod_cast (show n = 2 * (n / 2) by omega)
    rw [hh] at h ⊢
    linarith [sq_nonneg ((n/2 : ℕ) : ℝ)]
  · have hh : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
    have hc : ((n/2 : ℕ) : ℝ) ≤ ((n/2 : ℕ) : ℝ)^3 := by
      by_cases h₀ : n/2 = 0
      · simp [h₀]
      have h₁ : (1 : ℝ) ≤ ((n/2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n / 2 by omega)
      have h₂ : (1 : ℝ) ≤ ((n/2 : ℕ) : ℝ)^2 := by nlinarith
      nlinarith
    rw [hh] at h ⊢
    linarith

theorem square_bound (N X D : ℝ) (hD : 0 < D) :
    -(20 * N * X) ≤ 25 * N^2 * (X^2 / D) + 4 * D := by
  have hs := sq_nonneg (5 * N * X + 2 * D)
  field_simp
  linarith

theorem half_projection {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 5 ≤ ∑ i ∈ range (n/2), (x n i)^2 / d n i := by
  let k := n/2
  let m := (k : ℝ) * (n - (k : ℝ))
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by unfold k; omega)
  have hk' : (k : ℝ) < n := Nat.cast_lt.mpr (by unfold k; omega)
  have hm : 0 < m := mul_pos hk (sub_pos.mpr hk')
  have h := sum_le_sum (s := range k)
    (fun i _ => square_bound m (x n i) (d n i) (d_pos hn i))
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have hx : 2 * ∑ i ∈ range k, x n i = -m := by
    rw [x_prefix]
    unfold m
    ring
  have hd : 4 * ∑ i ∈ range k, d n i ≤ 5 * m^2 := d_half n
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 25 * m^2 by positivity)
  change 25 * m^2 * (1/5) ≤ 25 * m^2 * ∑ i ∈ range k, (x n i)^2 / d n i
  linarith [congrArg (fun y : ℝ => y * m) hx]
/-- Extend from the first half, dropping the middle summand for odd n. -/
theorem projection {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) / 5 ≤ ∑ i ∈ range n, (x n i)^2 / d n i := by
  let k := n/2
  let f := fun i => (x n i)^2 / d n i
  have hreflect : ∑ i ∈ range k, f (n-k+i) = ∑ i ∈ range k, f i := by
    rw [← sum_range_reflect (fun i => f (n-k+i)) k]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hi'' : i < n/2 := hi'
    rw [show n-k+(k-1-i) = n-1-i by unfold k; omega]
    have h₁ : x n (n-1-i) = -x n i := by
      unfold x
      rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    have h₂ : d n (n-1-i) = d n i := by
      unfold d
      rw [show n-1-(n-1-i) = i by omega, max_comm]
    unfold f
    rw [h₁, h₂, neg_sq]
  have hmore : ∑ i ∈ range k, f i ≤ ∑ i ∈ range (n-k), f i := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by unfold k; omega)) ?_
    exact fun i _ _ => div_nonneg (sq_nonneg _) (d_pos hn i).le
  have hill := sum_range_add f (n-k) k
  rw [Nat.sub_add_cancel (by unfold k; omega : k ≤ n), hreflect] at hill
  have hh : (1 : ℝ)/5 ≤ ∑ i ∈ range k, f i := half_projection hn
  change (2 : ℝ)/5 ≤ ∑ i ∈ range n, f i
  linarith

end CloitreSharp
end
end PartSharp

-- MatrixGain.lean
section PartMatrixGain
/-!
Projected lower bound, C2 p. 3. This uses a pair of finite quadratic forms.
The solve D w = b is given as an equation to avoid choosing an inverse.
-/

noncomputable section
namespace CloitreSharp
open Matrix Finset

variable {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}

/-- The diagonal block has the form D = I + R, where the diagonal-family
interaction R is symmetric, nonnegative and has row sums at most one. -/
theorem signed_row_bound {R : Matrix ι ι ℝ} (sym : Rᵀ = R)
    (nn : ∀ i j, 0 ≤ R i j) (sub : ∀ i, ∑ j, R i j ≤ 1) (z : ι → ℝ)
    (a : ℝ) (ha : a^2 = 1) :
    a * (z ⬝ᵥ (R *ᵥ z)) ≤ z ⬝ᵥ z := by
  have he : ∑ i, ∑ j, R i j * (z i)^2 ≤ z ⬝ᵥ z := by
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub i)
  have he' : ∑ i, ∑ j, R i j * (z j)^2 ≤ z ⬝ᵥ z := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun j _ => sum_le_sum (fun i _ => ?_))) he
    have hh : R i j = R j i := congrArg (fun M : Matrix ι ι ℝ => M j i) sym
    rw [hh]
  have h : 2 * (a * (z ⬝ᵥ (R *ᵥ z))) ≤
      (∑ i, ∑ j, R i j * (z i)^2) + (∑ i, ∑ j, R i j * (z j)^2) := by
    unfold dotProduct
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have ht : 2 * (a * (z i * z j)) ≤ z i ^ 2 + z j ^ 2 := by
      have hh := congrArg (fun y : ℝ => y * (z j)^2) ha
      linarith [sq_nonneg (z i - a * z j)]
    linarith [mul_le_mul_of_nonneg_left ht (nn i j)]
  linarith

end CloitreSharp
end
end PartMatrixGain

-- FitCore.lean
section PartFitCore
/-! Full-board variables in the centered coordinates used by the deletion estimate. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

abbrev Diag (n : ℕ) := Fin (2*n-1) ⊕ Fin (2*n-1)
def prices (x : Label n → ℝ) (b : Finset (Label n)) := exp (along x b) / n
def slacks (x : Label n → ℝ) : Label n → ℝ
  | .inl _ => 0
  | .inr l => exp (x (.inr l))

def objective (x : Label n → ℝ) :=
  (∑ b ∈ support (univ : Finset (Square n)), prices x b) +
    (∑ l : Diag n, exp (x (.inr l))) - ∑ i, x i

structure Reference (W : Fin n → Fin n → ℝ) : Prop where
  lower : ∀ i j, 1/5 ≤ (n:ℝ)*W i j
  upper : ∀ i j, (n:ℝ)*W i j ≤ 6/5
  row : ∀ i, ∑ j, W i j = 1
  col : ∀ j, ∑ i, W i j = 1
  diag : ∀ l : Diag n, (∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then W i j else 0) ≤ 4/5

theorem along_xy (x : Label n → ℝ) (i j : Fin n) :
    along x (labels (i,j)) = x (rowTag i) + x (colTag j) +
      x (.inr (.inl (diff (i,j)))) + x (.inr (.inr (plus (i,j)))) := by
  simp [along,labels,rowTag,colTag,add_assoc]

end QD.Queens.StartFit
end
end PartFitCore

-- FitSums.lean
section PartFitSums
/-! Full-board sums in the original label universe. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem cells (p : Finset (Label n) → ℝ) :
    (∑ b ∈ support (univ : Finset (Square n)), p b) = ∑ i, ∑ j, p (labels (i,j)) := by
  rw [support,sum_image labelsInjective.injOn,Fintype.sum_prod_type]

theorem load_xy (p : Finset (Label n) → ℝ) (l : Label n) :
    load (support univ) p l = ∑ i, ∑ j, if l ∈ labels (i,j) then p (labels (i,j)) else 0 := by
  rw [load,star,sum_filter,cells]

theorem load_row (p : Finset (Label n) → ℝ) (i : Fin n) :
    load (support univ) p (rowTag i) = ∑ j, p (labels (i,j)) := by
  rw [load_xy,sum_comm]
  simp [rowTag,labels]

theorem load_col (p : Finset (Label n) → ℝ) (j : Fin n) :
    load (support univ) p (colTag j) = ∑ i, p (labels (i,j)) := by
  rw [load_xy]
  simp [colTag,labels]

theorem diag_unique (i : Fin n) (l : Diag n) : ∀ j k : Fin n,
    Sum.inr l ∈ labels (i,j) → Sum.inr l ∈ labels (i,k) → j = k := by
  intro j k a b
  rcases l with l|l <;> simp [labels,Fin.ext_iff,diff,plus] at a b ⊢ <;> omega

private theorem diagSum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f g : α → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (u : β ⊕ β → ℝ) :
    (∑ i, (|u (.inl (f i))| + |u (.inr (g i))|)) ≤ ∑ j, |u j| := by
  rw [sum_add_distrib, Fintype.sum_sum_type]
  apply add_le_add
  · rw [← sum_image (f:=fun i => |u (.inl i)|) hf.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  · rw [← sum_image (f:=fun i => |u (.inr i)|) hg.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

theorem diagRow (x : Label n → ℝ) (i : Fin n) :
    (∑ j, (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|)) ≤
      ∑ l : Diag n, |x (.inr l)| := by
  apply diagSum (fun j => diff (i,j)) (fun j => plus (i,j)) _ _ (fun l => x (.inr l))
  all_goals intro j k h; simp [Fin.ext_iff,diff,plus] at h ⊢; omega

theorem diagCol (x : Label n → ℝ) (j : Fin n) :
    (∑ i, (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|)) ≤
      ∑ l : Diag n, |x (.inr l)| := by
  apply diagSum (fun i => diff (i,j)) (fun i => plus (i,j)) _ _ (fun l => x (.inr l))
  all_goals intro i k h; simp [Fin.ext_iff,diff,plus] at h ⊢; omega

end QD.Queens.StartFit
end
end PartFitSums

-- Coercive.lean
section PartCoercive
/-! A strictly feasible trial measure controls every cell log and diagonal log
on the initial sublevel. No stationarity assumption enters these bounds. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def embed (W : Fin n → Fin n → ℝ) : Finset (Label n) → ℝ :=
  Function.extend labels (fun u => W u.1 u.2) (fun _ => 0)

lemma on_grid (W : Fin n → Fin n → ℝ) (i j : Fin n) : embed W (labels (i,j)) = W i j :=
  labelsInjective.extend_apply (fun u => W u.1 u.2) _ (i,j)

lemma tangentCost (u a : ℝ) (h : 1/5 ≤ a) (k : a ≤ 6/5) :
    |u| ≤ 5*(exp u - a*u) := by
  rcases le_total u 0 with hu|hu
  · rw [abs_of_nonpos hu]
    linarith only [mul_le_mul_of_nonpos_right h hu, exp_pos u]
  rw [abs_of_nonneg hu]
  have z : u ≤ exp u / exp 1 := by rw [← exp_sub]; linarith only [add_one_le_exp (u-1)]
  have l := (le_div_iff₀ (exp_pos 1)).mp z
  linarith only [l,hu,mul_le_mul_of_nonneg_left (add_one_le_exp 1) hu,
    mul_le_mul_of_nonneg_right k hu]

variable {W : Fin n → Fin n → ℝ}

lemma refAxis (ref : Reference W) (l : Fin n ⊕ Fin n) :
    load (support univ) (embed W) (.inl l) = 1 := by
  rcases l with i|j
  · change load _ _ (rowTag i) = _
    simp only [load_row,on_grid,ref.row]
  · change load _ _ (colTag j) = _
    simp only [load_col,on_grid,ref.col]

def unused (W : Fin n → Fin n → ℝ) (l : Diag n) :=
  1 - load (support univ) (embed W) (.inr l)

theorem refSlack (ref : Reference W) (hn : 0 < (n:ℝ)) (l : Diag n) :
    1/5 ≤ unused W l ∧ unused W l ≤ 6/5 := by
  unfold unused
  rw [load_xy]
  simp only [on_grid]
  have nn (i j) : 0 ≤ W i j := nonneg_of_mul_nonneg_right
    (le_trans (by norm_num) (ref.lower i j)) hn
  have pos : 0 ≤ ∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then W i j else 0 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => ite_nonneg (nn i j) le_rfl
  constructor <;> linarith only [pos,ref.diag l]

theorem linearValue (ref : Reference W) (x : Label n → ℝ) :
    (∑ i, x i) = (∑ b ∈ support (univ : Finset (Square n)), embed W b * along x b) +
       ∑ l : Diag n, unused W l * x (.inr l) := by
  rw [← dot_load, Fintype.sum_sum_type, Fintype.sum_sum_type
    (fun i => x i * load (support univ) (embed W) i),add_assoc,← sum_add_distrib]
  congr 1
  · simp only [refAxis ref,mul_one]
  · apply sum_congr rfl
    intro l _
    unfold unused
    ring

def cellCost (x : Label n → ℝ) := ∑ i, ∑ j, |along x (labels (i,j))|
def diagCost (x : Label n → ℝ) := ∑ l : Diag n, |x (.inr l)|

theorem sublevel (ref : Reference W) (hn : 0 < (n:ℝ)) (x : Label n → ℝ)
    (low : objective x ≤ 5*n) :
    cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n := by
  have cb (b) (hb : b ∈ support (univ : Finset (Square n))) :
      |along x b| ≤ 5*(n:ℝ)*(prices x b - embed W b*along x b) := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hb
    rw [on_grid,prices]
    refine (tangentCost _ _ (ref.lower i j) (ref.upper i j)).trans_eq ?_
    field_simp
  have c := sum_le_sum cb
  rw [cells,← mul_sum,sum_sub_distrib] at c
  have ds (l : Diag n) : |x (.inr l)| ≤ 5*(exp (x (.inr l)) - unused W l*x (.inr l)) :=
    tangentCost _ _ (refSlack ref hn l).1 (refSlack ref hn l).2
  have d := sum_le_sum (s:=univ) (fun l _ => ds l)
  rw [← mul_sum,sum_sub_distrib] at d
  rw [objective,linearValue ref] at low
  unfold cellCost diagCost
  linarith only [c,mul_le_mul_of_nonneg_left d hn.le, mul_le_mul_of_nonneg_left low hn.le]

theorem zeroCost (hn : 0 < (n:ℝ)) :
    objective (fun _ : Label n => (0:ℝ)) ≤ 5*n := by
  rw [objective,cells]
  simp only [prices,along,sum_const_zero,exp_zero,sum_const,card_univ,
    Fintype.card_fin,Fintype.card_sum,nsmul_eq_mul,sub_zero]
  have h : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have size : (↑(2*n-1) : ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast Nat.sub_le (2*n) 1
  rw [h]
  simp only [Nat.cast_add,mul_one]
  linarith only [size]

end QD.Queens.StartFit
end
end PartCoercive

-- GaugeBox.lean
section PartGaugeBox
/-! A common sublevel in the equal-means gauge is bounded.
For compactness the bound may depend on n. The mean estimates below
are uniform and will sharpen the box at a minimizer. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def rowSum (x : Label n → ℝ) := ∑ i, x (rowTag i)
def colSum (x : Label n → ℝ) := ∑ i, x (colTag i)

def shift (x : Label n → ℝ) (t : ℝ) : Label n → ℝ
  | .inl (.inl i) => x (rowTag i) + t
  | .inl (.inr i) => x (colTag i) - t
  | .inr l => x (.inr l)

theorem shift_axes (x : Label n → ℝ) (t : ℝ) :
    rowSum (shift x t) = rowSum x + (n:ℝ)*t ∧
    colSum (shift x t) = colSum x - (n:ℝ)*t := by
  simp [rowSum,colSum,rowTag,colTag,shift,sum_add_distrib,sum_sub_distrib,nsmul_eq_mul]

theorem shift_value (x : Label n → ℝ) (t : ℝ) :
    objective (shift x t) = objective x := by
  have eh (i j : Fin n) : along (shift x t) (labels (i,j)) = along x (labels (i,j)) := by
    rw [along_xy,along_xy]
    simp only [rowTag,colTag,shift]
    ring
  have total (u : Label n → ℝ) :
      ∑ i, u i = rowSum u + colSum u + ∑ l : Diag n, u (.inr l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i : Fin n ⊕ Fin n => u (.inl i))]
    rfl
  rw [objective,objective,cells,cells,total,total,(shift_axes x t).1,(shift_axes x t).2]
  simp only [prices,eh,shift]
  ring

theorem normalize (hn : 0 < (n:ℝ)) (x : Label n → ℝ) :
    ∃ y : Label n → ℝ, rowSum y = colSum y ∧ objective y = objective x := by
  let t := (colSum x-rowSum x)/(2*(n:ℝ))
  refine ⟨shift x t,?_,shift_value _ _⟩
  rw [(shift_axes x t).1,(shift_axes x t).2]
  unfold t
  field_simp
  ring

lemma coreBound (x : Label n → ℝ) (i j : Fin n) :
    |x (rowTag i) + x (colTag j)| ≤ |along x (labels (i,j))| +
      (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|) := by
  rw [along_xy]
  generalize x (rowTag i) + x (colTag j) = a
  generalize x (.inr (.inl (diff (i,j)))) = b
  generalize x (.inr (.inr (plus (i,j)))) = c
  rw [show |a| = |(a+b+c) - (b+c)| by ring_nf]
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))

theorem axesCost (x : Label n → ℝ)
    (bound : cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n) :
    (∑ i, ∑ j, |x (rowTag i) + x (colTag j)|) ≤ 25*(n:ℝ)*n := by
  refine le_trans ?_ bound
  unfold cellCost
  rw [show (n:ℝ)*diagCost x = ∑ _i : Fin n, diagCost x by simp [nsmul_eq_mul],
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := sum_le_sum (s:=univ) (fun j _ => coreBound x i j)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (diagRow x i))

theorem means (hn : 0 < (n:ℝ)) (x : Label n → ℝ) (eq : rowSum x = colSum x)
    (bound : (∑ i, ∑ j, |x (rowTag i) + x (colTag j)|) ≤ 25*(n:ℝ)*n) :
    |rowSum x| ≤ 25/2*n ∧ |colSum x| ≤ 25/2*n := by
  have h : |∑ i, ∑ j, (x (rowTag i) + x (colTag j))| ≤ 25*(n:ℝ)*n :=
    (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans bound)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
  change |(n:ℝ)*rowSum x + (n:ℝ)*colSum x| ≤ _ at h
  rw [← eq,←mul_add,abs_mul,abs_of_pos hn,mul_comm (25*(n:ℝ))] at h
  have v := le_of_mul_le_mul_left h hn
  rw [← eq]
  rw [abs_le] at v
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [v]

theorem diagBound (hn : 0 < (n:ℝ)) (x : Label n → ℝ)
    (bound : cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n) :
    diagCost x ≤ 25*(n:ℝ) := by
  have h : 0 ≤ cellCost x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,bound]

private lemma axisBox (hn : 0 < (n:ℝ)) (a : ℝ) (b : Fin n → ℝ)
    (bound : (∑ i, |a + b i|) ≤ 25*(n:ℝ)*n)
    (other : |∑ i, b i| ≤ 25/2*n) :
    |a| ≤ 25*(n:ℝ) + 25/2 := by
  have h := (abs_sum_le_sum_abs _ _).trans bound
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have y := abs_sub ((n:ℝ)*a + ∑ i, b i) (∑ i, b i)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hn] at y
  apply le_of_mul_le_mul_left _ hn
  linarith only [y,h,other]

theorem boxBound {W : Fin n → Fin n → ℝ} (ref : Reference W) (hn : 0 < (n:ℝ))
    (x : Label n → ℝ) (eq : rowSum x = colSum x) (low : objective x ≤ 5*n) :
    ∀ l, |x l| ≤ 25*(n:ℝ)+25/2 := by
  have h := sublevel ref hn x low
  have b := axesCost x h
  obtain ⟨r,c⟩ := means hn x eq b
  rintro ((i|j)|l)
  · apply axisBox hn _ (fun j => x (colTag j)) _ c
    exact (single_le_sum (f:=fun i => ∑ j, |x (rowTag i)+x (colTag j)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)).trans b
  · apply axisBox hn _ (fun i => x (rowTag i)) _ r
    rw [sum_comm] at b
    have d := (single_le_sum (f:=fun j => ∑ i, |x (rowTag i)+x (colTag j)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)).trans b
    simpa only [add_comm,colTag] using d
  · have d := diagBound hn x h
    have p : |x (.inr l)| ≤ diagCost x :=
      single_le_sum (f:=fun i : Diag n => |x (.inr i)|) (fun _ _ => abs_nonneg _) (mem_univ l)
    linarith only [p,d]

end QD.Queens.StartFit
end
end PartGaugeBox

-- BFitLine.lean
section PartBFitLine
/-! A balanced line has mean exponential one. Global log estimates on
the opposite axis and the diagonals therefore control its axis coordinate. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem lineCeiling {a : ℝ} (hn : 0 < (n : ℝ)) (r y d : Fin n → ℝ)
    (line : (∑ i, exp (r i)/(n:ℝ)) = 1)
    (mean : -(25/2)*(n:ℝ) ≤ ∑ i, y i)
    (cost : (∑ i, d i) ≤ 25*(n:ℝ))
    (point : ∀ i, a + y i + 1 ≤ exp (r i) + d i) : a ≤ 75/2 := by
  have E := congrArg (fun z : ℝ => z*(n:ℝ)) line
  simp only [sum_mul,div_mul_cancel₀ _ hn.ne',one_mul] at E
  have h := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [E,mean,cost,h]

theorem lineFloor {a : ℝ} (hn : 0 < (n : ℝ)) (r : Fin n → ℝ)
    (line : (∑ i, exp (r i)/(n:ℝ)) = 1)
    (point : ∀ i, r i ≤ a+75/2) : -(75/2) ≤ a := by
  have h : 1 ≤ exp (a+75/2) := calc
    _ = _ := line.symm
    _ ≤ ∑ _i : Fin n, exp (a+75/2)/(n:ℝ) := by
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (exp_le_exp.mpr (point i)) hn.le
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
  linarith only [one_le_exp_iff.mp h]

theorem diagFloor {a p : ℝ} (bal : exp a + p = 1) (hi : p ≤ exp (a+75)) :
    -76 ≤ a := by
  have h : 1 ≤ exp (a+76) := calc
    _ = _ := bal.symm
    _ ≤ exp (a+75) + exp (a+75) := add_le_add (exp_le_exp.mpr (by linarith)) hi
    _ = exp (a+75)*(1+1) := by ring
    _ ≤ exp (a+75)*exp 1 := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1;ring
  linarith only [one_le_exp_iff.mp h]

theorem linePoint (x : Label n → ℝ) (i j : Fin n) :
    x (rowTag i) + x (colTag j) + 1 ≤ exp (along x (labels (i,j))) +
      (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|) := by
  rw [along_xy]
  have h := add_one_le_exp (x (rowTag i) + x (colTag j) +
    x (.inr (.inl (diff (i,j)))) + x (.inr (.inr (plus (i,j)))))
  linarith only [h,neg_le_abs (x (.inr (.inl (diff (i,j))))),
    neg_le_abs (x (.inr (.inr (plus (i,j)))))]

theorem pointDiag (x : Label n → ℝ) (rows : ∀ i, x (rowTag i) ≤ 75/2)
    (cols : ∀ j, x (colTag j) ≤ 75/2) (diags : ∀ l : Diag n, x (.inr l) ≤ 0)
    (l : Diag n) (i j : Fin n) (h : Sum.inr l ∈ labels (i,j)) :
    prices x (labels (i,j)) ≤ exp (x (.inr l) + 75) / n := by
  unfold prices
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp,along_xy]
  rcases l with l|l
  · simp [labels] at h
    subst l
    linarith only [rows i,cols j,diags (.inr (plus (i,j)))]
  · simp [labels] at h
    subst l
    linarith only [rows i,cols j,diags (.inl (diff (i,j)))]

end QD.Queens.StartFit
end
end PartBFitLine

-- BoundFit.lean
section PartBoundFit
/-! A bound of 76 in the centered coordinates of every balanced full fit
satisfying the aggregate estimates. The constant is independent of size. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem diagonalLoad (hn : 0 < (n : ℝ)) (x : Label n → ℝ)
    (rows : ∀ i, x (rowTag i) ≤ 75/2) (cols : ∀ j, x (colTag j) ≤ 75/2)
    (diags : ∀ l : Diag n, x (.inr l) ≤ 0) (l : Diag n) :
    load (support univ) (prices x) (.inr l) ≤ exp (x (.inr l) + 75) := by
  let c := exp (x (.inr l) + 75) / (n:ℝ)
  rw [load_xy]
  calc
    _ ≤ ∑ _i : Fin n, c := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      let s := univ.filter (fun j : Fin n => Sum.inr l ∈ labels (i,j))
      have hc : s.card ≤ 1 := card_le_one.mpr (fun j h k g =>
        diag_unique i l j k (mem_filter.mp h).2 (mem_filter.mp g).2)
      have hh : (s.card:ℝ) ≤ 1 := by exact_mod_cast hc
      refine (sum_le_card_nsmul s _ c (fun j h =>
        pointDiag x rows cols diags l i j (mem_filter.mp h).2)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (by unfold c; positivity) hh
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold c
      field_simp

theorem uniform (hn : 0 < n) (x : Label n → ℝ)
    (bal : QD.balance (support (univ : Finset (Square n))) (prices x) (slacks x))
    (means : -(25/2)*(n:ℝ) ≤ ∑ i, x (rowTag i) ∧ -(25/2)*(n:ℝ) ≤ ∑ i, x (colTag i))
    (d : (∑ l : Diag n, |x (.inr l)|) ≤ 25*(n:ℝ)) : ∀ i, |x i| ≤ 76 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have row (i : Fin n) : (∑ j, exp (along x (labels (i,j))) / n) = 1 := by
    have H := bal (rowTag i)
    rw [load_row] at H
    simpa only [rowTag,slacks,zero_add,prices] using H
  have col (j : Fin n) : (∑ i, exp (along x (labels (i,j))) / n) = 1 := by
    have H := bal (colTag j)
    rw [load_col] at H
    simpa only [colTag,slacks,zero_add,prices] using H
  have diag (l : Diag n) : x (.inr l) ≤ 0 := by
    have H := bal (.inr l)
    rw [slacks] at H
    have nn : 0 ≤ load (support univ) (prices x) (.inr l) :=
      sum_nonneg fun _ _ => div_nonneg (exp_pos _).le hn'.le
    exact exp_le_one_iff.mp (by linarith only [H, nn])
  have rh (i : Fin n) : x (rowTag i) ≤ 75/2 :=
    lineCeiling hn' _ _ _ (row i) means.2 ((diagRow x i).trans d) (linePoint x i)
  have ch (j : Fin n) : x (colTag j) ≤ 75/2 := by
    refine lineCeiling hn' _ _ _ (col j) means.1 ((diagCol x j).trans d) ?_
    intro i
    rw [add_comm (x (colTag j))]
    exact linePoint x i j
  rintro ((i|j)|l)
  · change |x (rowTag i)| ≤ 76
    have lo : -(75/2) ≤ x (rowTag i) := by
      refine lineFloor hn' _ (row i) (fun j => ?_)
      rw [along_xy]
      linarith only [ch j,diag (.inl (diff (i,j))),diag (.inr (plus (i,j)))]
    rw [abs_le]
    constructor <;> linarith only [rh i,lo]
  · change |x (colTag j)| ≤ 76
    have lo : -(75/2) ≤ x (colTag j) := by
      refine lineFloor hn' _ (col j) (fun i => ?_)
      rw [along_xy]
      linarith only [rh i,diag (.inl (diff (i,j))),diag (.inr (plus (i,j)))]
    rw [abs_le]
    constructor <;> linarith only [ch j,lo]
  · rw [abs_le]
    exact ⟨diagFloor (bal (.inr l)) (diagonalLoad hn' x rh ch diag l),
      (diag l).trans (by norm_num)⟩

end QD.Queens.StartFit
end
end PartBoundFit

-- Stationary.lean
section PartStationary
/-! Exact variation of the scaled full-board objective in one coordinate.
A finite move by minus the logarithm of the total mass proves balance. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

private lemma optimal_mass (w : ℝ) (low : ∀ t : ℝ, t ≤ (exp t - 1) * w) : w = 1 := by
  have hw : 0 < w := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)) h
    linarith only [H,low 1]
  have z := low (-log w)
  rw [exp_neg, exp_log hw, sub_mul, inv_mul_cancel₀ hw.ne', one_mul] at z
  by_contra h
  linarith only [z, log_lt_sub_one_of_pos hw h]

private def bump (x : Label n → ℝ) (i : Label n) (t : ℝ) (j : Label n) : ℝ :=
  x j + if i = j then t else 0

private lemma cell_shift (x : Label n → ℝ) (i : Label n) (t : ℝ)
    (b : Finset (Label n)) :
    prices (bump x i t) b = prices x b + (exp t - 1) * (if i ∈ b then prices x b else 0) := by
  unfold prices along bump
  rw [sum_add_distrib, sum_ite_eq b i (fun _ => t)]
  split
  · rw [exp_add]; ring
  · simp

private lemma slack_shift (x : Label n → ℝ) (i : Label n) (t : ℝ) :
    (∑ l : Diag n, exp (bump x i t (.inr l))) =
      (∑ l : Diag n, exp (x (.inr l))) + (exp t - 1) * slacks x i := by
  cases i with
  | inl a => simp [bump, slacks]
  | inr a =>
    have H (l : Diag n) : exp (bump x (.inr a) t (.inr l)) =
        exp (x (.inr l)) + if a = l then (exp t - 1) * exp (x (.inr l)) else 0 := by
      simp only [bump, Sum.inr.injEq]
      split
      · rw [exp_add]; ring
      · simp
    simp_rw [H]
    rw [sum_add_distrib, sum_ite_eq]
    simp [slacks]

theorem stationary (x : Label n → ℝ) (opt : ∀ y : Label n → ℝ, objective x ≤ objective y) :
    balance (support (univ : Finset (Square n))) (prices x) (slacks x) := by
  intro i
  apply optimal_mass
  intro t
  have E := opt (bump x i t)
  unfold objective at E
  simp_rw [cell_shift] at E
  have total : (∑ j, bump x i t j) = (∑ j, x j) + t := by
    unfold bump
    rw [sum_add_distrib, sum_ite_eq univ i (fun _ => t), if_pos (mem_univ i)]
  rw [slack_shift, total, sum_add_distrib, ← mul_sum] at E
  rw [load, star, sum_filter, mul_add]
  linarith only [E]

end QD.Queens.StartFit
end
end PartStationary

-- FitFrame.lean
section PartFitFrame
/-! Recover the original unscaled labels, the full frame and its reference. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

def unscale (x : Label n → ℝ) (i : Label n) :=
  x i - axisHalf (signed univ univ) i * log (n:ℝ)

def asFrame (x : Label n → ℝ) : Frame n :=
  ⟨univ,univ,univ,prices x,slacks x,unscale x⟩

theorem unscale_prices (hn : 0 < (n:ℝ)) (x : Label n → ℝ) (a : Square n) :
    prices x (labels a) = exp (along (unscale x) (labels a)) := by
  have mask : Masked (univ : Finset (Square n)) univ univ := by simp [Masked]
  have hc : ∑ i ∈ labels a, |signed univ univ i| = 2 :=
    axesCount mask _ (mem_image_of_mem labels (mem_univ a))
  have h : along (unscale x) (labels a) = along x (labels a) - log (n:ℝ) := by
    simp only [along,unscale,axisHalf,div_eq_mul_inv,sum_sub_distrib,← sum_mul,hc]
    ring
  rw [h,exp_sub,exp_log hn,prices]

theorem full (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x))
    (bounds : ∀ i, |x i| ≤ 76) : Plan.Full (asFrame x) 76 := by
  refine ⟨?_,rfl,by simp [Frame.m,asFrame],?_⟩
  · have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨exp (4*76), exp (-(4*76)), exp (-76), 1, ?_⟩
    change Margins univ univ univ (prices x) (slacks x) (unscale x) _ _ _ _
    refine ⟨by simp [Masked],by simpa using hn,one_le_exp_iff.mpr (by norm_num),
      exp_pos _,exp_pos _,zero_lt_one,bal,?_,?_,fun a _ => unscale_prices hp x a,?_,?_⟩
    · intro i hi
      cases i with
      | inl a => rfl
      | inr l => simp [rows,cols,rowTag,colTag] at hi
    · intro i hi
      rcases i with (i|j)|l
      · simp [rows,cols,rowTag,colTag] at hi
      · simp [rows,cols,rowTag,colTag] at hi
      · refine ⟨exp_le_exp.mpr (abs_le.mp (bounds (.inr l))).1, ?_⟩
        simp [slacks,unscale,axisHalf,signed,rows,cols,rowTag,colTag]
    · intro a _
      have h : |along x (labels a)| ≤ 4*76 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _i ∈ labels a, (76:ℝ) := sum_le_sum (fun i _ => bounds i)
          _ = 4*76 := by simp
      rw [card_univ,Fintype.card_fin,prices]
      exact ⟨div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).1) hp.le,
        div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).2) hp.le⟩
    · intro _ _ _ _
      exact ⟨univ,Subset.rfl,by simp,fun _ _ => ⟨mem_univ _,mem_univ _⟩⟩
  · intro i
    simpa [asFrame, Frame.m,Frame.g,coord,unscale] using bounds i

end QD.Queens.StartFit
end
end PartFitFrame

-- FitFrameRef.lean
section PartFitFrameRef
/-! Exact identification of the objective with the log comparison
reference, including the contribution from every diagonal label. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

theorem cell_total (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    ∑ b ∈ support (univ : Finset (Square n)), prices x b = n := by
  have row (i : Fin n) : (∑ j, prices x (labels (i,j))) = 1 := by
    simpa [load_row,slacks,rowTag] using
      (show slacks x (rowTag i) + (∑ j, prices x (labels (i,j))) = 1 by
        rw [← load_row]; exact bal _)
  rw [cells]
  simp [row]

theorem diag_total (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    ∑ l : Diag n, exp (x (.inr l)) = 2*(n:ℝ)-2 := by
  have mass : (∑ i, load (support univ) (prices x) i) = 4*(n:ℝ) := by
    unfold load star
    simp only [sum_filter]
    rw [sum_comm]
    have count (b : Finset (Label n)) (h : b ∈ support univ) :
        (∑ i, if i ∈ b then prices x b else 0) = 4*prices x b := by
      have card : b.card = 4 := (linear univ).1 b h
      rw [sum_ite_mem _ _ (fun _ => prices x b), univ_inter, sum_const, card, nsmul_eq_mul]
      norm_num
    rw [sum_congr rfl count, ← mul_sum,cell_total x bal]
  have slack : (∑ i, slacks x i) = ∑ l : Diag n, exp (x (.inr l)) := by
    rw [Fintype.sum_sum_type]
    simp [slacks]
  have total := sum_congr (s₁:=univ) rfl (fun i _ => bal i)
  rw [sum_add_distrib, slack, mass, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  have small : 1 ≤ 2*n := by omega
  simp only [Label,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_sub small,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at total
  linarith only [total]

theorem log_total (x : Label n → ℝ) :
    (∑ i, unscale x i) = (∑ i, x i) - (n:ℝ)*log (n:ℝ) := by
  have axes : (∑ i : Label n, axisHalf (signed univ univ) i) = n := by
    simp [Fintype.sum_sum_type, axisHalf, signed, rows, cols, rowTag, colTag, nsmul_eq_mul]
    ring
  simp only [unscale,sum_sub_distrib,←sum_mul,axes]

theorem reference_eq (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    logT n (unscale x) - log (n.factorial:ℝ) = objective x - ((4:ℝ)*n - 2) - n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [objective,cell_total x bal,diag_total hn x bal,logT,log_total,
    log_div (by positivity) (by positivity),log_pow]
  ring

end QD.Queens.StartFit
end
end PartFitFrameRef

namespace QD.Queens.StartFit
noncomputable def reduced (n : ℕ) (x : Label n → ℝ) := objective x - ((4:ℝ)*n - 2) - n

end QD.Queens.StartFit
-- FitMinimum.lean
section PartFitMinimum
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem objective_continuous : Continuous (objective (n:=n)) := by
  unfold objective
  refine Continuous.sub (Continuous.add ?_ ?_) ?_
  · refine continuous_finsetSum _ fun b _ => ?_
    exact (Real.continuous_exp.comp (continuous_finsetSum b fun i _ =>
      (continuous_apply i : Continuous (fun x : Label n → ℝ => x i)))).div_const _
  · exact continuous_finsetSum _ fun l _ => Real.continuous_exp.comp (continuous_apply (Sum.inr l))
  · exact continuous_finsetSum _ fun _ _ => continuous_apply _

theorem existsMinimum {W : Fin n → Fin n → ℝ} (ref : Reference W) (hn : 0 < (n:ℝ)) :
    ∃ x : Label n → ℝ, rowSum x = colSum x ∧
      ∀ y : Label n → ℝ, objective x ≤ objective y := by
  let bound := 25*(n:ℝ)+25/2
  let S := Set.Icc (fun _ : Label n => -bound) (fun _ => bound)
  have nonneg : 0 ≤ bound := by unfold bound; positivity
  have origin : (fun _ : Label n => (0:ℝ)) ∈ S :=
    ⟨fun _ => neg_nonpos.mpr nonneg,fun _ => nonneg⟩
  have compact : IsCompact S := isCompact_Icc
  obtain ⟨z,_,minimal⟩ := compact.exists_isMinOn ⟨_,origin⟩ objective_continuous.continuousOn
  obtain ⟨x,eq,ex⟩ := normalize hn z
  refine ⟨x,eq,?_⟩
  intro y
  rw [ex]
  rcases le_total (objective y) (5*n) with h|h
  · obtain ⟨v,e,w⟩ := normalize hn y
    have low := boxBound ref hn v e (w.le.trans h)
    have mem : v ∈ S := ⟨fun i => (abs_le.mp (low i)).1,fun i => (abs_le.mp (low i)).2⟩
    exact (minimal mem).trans w.le
  exact (minimal origin).trans ((zeroCost hn).trans h)

structure Fitted (x : Label n → ℝ) : Prop where
  equal : rowSum x = colSum x
  optimal : ∀ y : Label n → ℝ, objective x ≤ objective y
  balanced : balance (support univ) (prices x) (slacks x)
  bounded : ∀ i, |x i| ≤ 76
  start : Plan.Full (asFrame x) 76
  value : logT n (unscale x) - log (n.factorial:ℝ) = reduced n x

end QD.Queens.StartFit
end
end PartFitMinimum

-- FitUnique.lean
section PartFitUnique
/-! Pairing the difference of two balance equations with the difference
of their log coordinates forces identical prices and diagonal logs.
Equal axis means then fix the one remaining gauge freedom. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ} {x y : Label n → ℝ}

private lemma exp_mono_product (a b : ℝ) :
    0 ≤ (exp a - exp b)*(a-b) := by
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)) (sub_nonneg.mpr h)

private lemma balance_pair (z g : Label n → ℝ)
    (h : balance (support univ) (prices z) (slacks z)) :
    (∑ b ∈ support (univ : Finset (Square n)), prices z b * along g b) +
      (∑ l : Diag n, exp (z (.inr l)) * g (.inr l)) = ∑ i, g i := by
  have E (i : Label n) : g i * load (support univ) (prices z) i + slacks z i * g i = g i := by
    linarith only [congrArg (fun t => g i * t) (h i)]
  have sumE := sum_congr (s₁:=univ) rfl (fun i _ => E i)
  rw [sum_add_distrib, dot_load, Fintype.sum_sum_type (fun i => slacks z i * g i)] at sumE
  simpa only [slacks,zero_mul,sum_const_zero,zero_add] using sumE

theorem balanced_exact (hn : 0 < n)
    (hx : balance (support univ) (prices x) (slacks x))
    (hy : balance (support univ) (prices y) (slacks y)) :
    (∀ i j : Fin n, along x (labels (i,j)) = along y (labels (i,j))) ∧
    (∀ l : Diag n, x (.inr l) = y (.inr l)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let g (i : Label n) := x i - y i
  have diff (b : Finset (Label n)) : along g b = along x b - along y b := by
    simp only [along,g,sum_sub_distrib]
  let A (b : Finset (Label n)) := (prices x b - prices y b) * along g b
  let B (l : Diag n) := (exp (x (.inr l)) - exp (y (.inr l))) * g (.inr l)
  have nnA (b) (_ : b ∈ support (univ : Finset (Square n))) : 0 ≤ A b := by
    unfold A prices
    rw [← sub_div,div_mul_eq_mul_div,diff]
    exact div_nonneg (exp_mono_product _ _) hp.le
  have nnB (l : Diag n) (_ : l ∈ univ) : 0 ≤ B l := exp_mono_product _ _
  have E : (∑ b ∈ support (univ : Finset (Square n)), A b) + (∑ l, B l) = 0 := by
    simp only [A,B,sub_mul,sum_sub_distrib]
    linarith only [balance_pair x g hx,balance_pair y g hy]
  obtain ⟨sel,diag⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg nnA) (sum_nonneg nnB)).mp E
  constructor
  · intro i j
    have e := (sum_eq_zero_iff_of_nonneg nnA).mp sel _ (mem_image_of_mem labels (mem_univ (i,j)))
    unfold A prices at e
    rw [←sub_div,div_mul_eq_mul_div,diff,div_eq_zero_iff] at e
    rcases mul_eq_zero.mp (e.resolve_right hp.ne') with h|h
    · exact exp_injective (sub_eq_zero.mp h)
    · exact sub_eq_zero.mp h
  · intro l
    have e := (sum_eq_zero_iff_of_nonneg nnB).mp diag l (mem_univ l)
    rcases mul_eq_zero.mp e with h|h
    · exact exp_injective (sub_eq_zero.mp h)
    · exact sub_eq_zero.mp h

theorem same_prices (hn : 0 < n) (hx : Fitted x) (hy : Fitted y) :
    (∀ i j : Fin n, prices x (labels (i,j)) = prices y (labels (i,j))) ∧
    (∀ l : Diag n, x (.inr l) = y (.inr l)) := by
  obtain ⟨grid,diag⟩ := balanced_exact hn hx.balanced hy.balanced
  refine ⟨fun i j => ?_,diag⟩
  rw [prices,prices,grid]

theorem normalized_unique (hn : 0 < n)
    (hx : balance (support univ) (prices x) (slacks x))
    (hy : balance (support univ) (prices y) (slacks y))
    (ex : rowSum x = colSum x) (ey : rowSum y = colSum y) : x = y := by
  obtain ⟨grid,diag⟩ := balanced_exact hn hx hy
  have axes (i j : Fin n) : x (rowTag i) + x (colTag j) = y (rowTag i) + y (colTag j) := by
    have h := grid i j
    rw [along_xy,along_xy,diag,diag] at h
    exact add_right_cancel (add_right_cancel h)
  have line (i : Fin n) :
      (n:ℝ) * x (rowTag i) + colSum x = (n:ℝ) * y (rowTag i) + colSum y := by
    have e := sum_congr (s₁:=univ) rfl (fun j _ => axes i j)
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,colSum] using e
  have totals : (n:ℝ) * rowSum x + (n:ℝ) * colSum x =
      (n:ℝ) * rowSum y + (n:ℝ) * colSum y := by
    have e := sum_congr (s₁:=univ) rfl (fun i _ => line i)
    simpa only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rowSum] using e
  rw [ex,ey] at totals
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have same : colSum x = colSum y := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [totals]
  have sameRow (i : Fin n) : x (rowTag i) = y (rowTag i) := by
    apply mul_left_cancel₀ hp.ne'
    exact add_right_cancel ((line i).trans (congrArg (_ + ·) same.symm))
  funext k
  rcases k with (i|j)|l
  · exact sameRow i
  · have h := axes ⟨0,hn⟩ j
    rw [sameRow] at h
    exact add_left_cancel h
  · exact diag l

theorem Fitted.unique (hn : 0 < n) (hx : Fitted x) (hy : Fitted y) : x = y :=
  normalized_unique hn hx.balanced hy.balanced hx.equal hy.equal

end QD.Queens.StartFit
end
end PartFitUnique

-- FitSymmetry.lean
section PartFitSymmetry
/-! Reflection across either diagonal preserves the full-board objective.
Use uniqueness at a minimum to transfer both symmetries to the prices. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private def reflectFit (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1))) : Label n → ℝ
  | .inl (.inl i) => x (colTag (r i))
  | .inl (.inr j) => x (rowTag (r j))
  | .inr (.inl k) => x (.inr (.inl (d k)))
  | .inr (.inr k) => x (.inr (.inr (p k)))

private lemma reflectPrice (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) (i j : Fin n) :
    prices (reflectFit x r d p) (labels (i,j)) = prices x (labels (r j,r i)) := by
  simp only [prices,along_xy,colTag,rowTag,reflectFit,hd,hp]
  rw [add_comm (x (.inl (.inr (r i))))]

private lemma reflectObjective (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) :
    objective (reflectFit x r d p) = objective x := by
  have C : (∑ i, ∑ j, prices (reflectFit x r d p) (labels (i,j))) =
      ∑ i, ∑ j, prices x (labels (i,j)) := by
    rw [sum_comm]
    refine Fintype.sum_equiv r _ _ fun j => Fintype.sum_equiv r _ _ fun i => ?_
    exact reflectPrice x r d p hd hp i j
  have L : (∑ i, reflectFit x r d p i) = ∑ i, x i := by
    simp only [Label,Fintype.sum_sum_type,reflectFit,colTag,rowTag]
    rw [Equiv.sum_comp r (fun i => x (.inl (.inr i))),Equiv.sum_comp r (fun i => x (.inl (.inl i))),
      Equiv.sum_comp d (fun k => x (.inr (.inl k))),Equiv.sum_comp p (fun k => x (.inr (.inr k)))]
    rw [add_comm (∑ i, x (.inl (.inr i)))]
  have S : (∑ l : Diag n, exp (reflectFit x r d p (.inr l))) =
      ∑ l : Diag n, exp (x (.inr l)) := by
    simp only [Diag,Fintype.sum_sum_type,reflectFit]
    rw [Equiv.sum_comp d (fun k => exp (x (.inr (.inl k)))),Equiv.sum_comp p (fun k => exp (x (.inr (.inr k))))]
  rw [objective,objective,L,S,cells,cells,C]

private lemma reflectInvariant (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x)
    (r : Equiv.Perm (Fin n)) (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) :
    x = reflectFit x r d p := by
  apply normalized_unique hn hx.balanced _ hx.equal
  · have row : rowSum (reflectFit x r d p) = colSum x :=
      Equiv.sum_comp r (fun i => x (colTag i))
    have col : colSum (reflectFit x r d p) = rowSum x :=
      Equiv.sum_comp r (fun i => x (rowTag i))
    rw [row,col,hx.equal]
  · apply stationary
    intro z
    rw [reflectObjective x r d p hd hp]
    exact hx.optimal z

private lemma main_diff (i j : Fin n) : (diff (i,j)).rev = diff (j,i) := by
  ext
  simp only [diff,Fin.val_rev]
  omega

private lemma main_plus (i j : Fin n) : plus (i,j) = plus (j,i) := by
  ext
  simp only [plus]
  omega

private lemma anti_diff (i j : Fin n) : diff (i,j) = diff (j.rev,i.rev) := by
  ext
  simp only [diff,Fin.val_rev]
  omega

private lemma anti_plus (i j : Fin n) : (plus (i,j)).rev = plus (j.rev,i.rev) := by
  ext
  simp only [plus,Fin.val_rev]
  omega

theorem sym_logs (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x) :
    (∀ i, x (rowTag i) = x (colTag i)) ∧ (∀ i, x (rowTag i) = x (colTag i.rev)) ∧
    (∀ k : Fin (2*n-1), x (.inr (.inl k)) = x (.inr (.inl k.rev))) ∧
    (∀ k : Fin (2*n-1), x (.inr (.inr k)) = x (.inr (.inr k.rev))) := by
  have E := reflectInvariant hn hx (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus
  have G := reflectInvariant hn hx Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus
  exact ⟨fun i => congrFun E (rowTag i), fun i => congrFun G (rowTag i),
    fun k => congrFun E (.inr (.inl k)),fun k => congrFun G (.inr (.inr k))⟩

theorem sym_prices (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x) (i j : Fin n) :
    prices x (labels (i,j)) = prices x (labels (j,i)) ∧
    prices x (labels (i,j)) = prices x (labels (j.rev,i.rev)) := by
  have E := reflectInvariant hn hx (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus
  have G := reflectInvariant hn hx Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus
  constructor
  · exact (congrArg (fun w => prices w (labels (i,j))) E).trans
      (reflectPrice x (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus i j)
  · exact (congrArg (fun w => prices w (labels (i,j))) G).trans
      (reflectPrice x Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus i j)

end QD.Queens.StartFit
end
end PartFitSymmetry

-- GainDefs.lean
section PartGainDefs
/-! The two non-axis blocks of the full shifted matrix, on the original labels. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix
variable {n : ℕ}

abbrev Ax (n : ℕ) := Fin n ⊕ Fin n

def crossB (x : Label n → ℝ) : Matrix (Ax n) (Diag n) ℝ :=
  Matrix.of fun i j => neighbour (support univ) (prices x) (.inl i) (.inr j)

def offD (x : Label n → ℝ) : Matrix (Diag n) (Diag n) ℝ :=
  Matrix.of fun i j => neighbour (support univ) (prices x) (.inr i) (.inr j)

end QD.Queens.StartFit
end
end PartGainDefs

-- GainTrace.lean
section PartGainTrace
/-! The tangent inequality for the log determinant by the affine Jacobi
identity. For Z = M - I and Y = (I + tZ)⁻¹ Z, the derivative deficit is
t tr(ZY). Each diagonal summand of ZY is the energy of a column of Y.
This argument needs no spectral decomposition. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem dot_pos (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i,mem_univ i,mul_self_pos.mpr hi⟩

private theorem segment (M : Matrix ι ι ℝ)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((1 + t • (M - 1)) *ᵥ x) := by
  rw [add_mulVec,one_mulVec,smul_mulVec,sub_mulVec,one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,zero_mul,add_zero]
    exact dot_pos x hx
  · linarith only [mul_pos h (pos x hx),
      mul_nonneg (sub_nonneg.mpr ht.2) (dot_pos x hx).le]

omit [DecidableEq ι] in
private theorem energy_trace (Z A Y : Matrix ι ι ℝ) (sym : Zᵀ = Z) (solve : A * Y = Z)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    0 ≤ (Z * Y).trace := by
  refine sum_nonneg fun i _ => ?_
  have eq : A *ᵥ Y.col i = Z.col i := by
    exact congrArg (fun B : Matrix ι ι ℝ => B.col i) solve
  change 0 ≤ ∑ j, Z i j * Y j i
  have E : (∑ j, Z i j * Y j i) = Y.col i ⬝ᵥ (A *ᵥ Y.col i) := by
    rw [eq,dotProduct_comm,dotProduct]
    refine sum_congr rfl fun j _ => ?_
    have h : Z j i = Z i j := congrArg (fun B : Matrix ι ι ℝ => B i j) sym
    rw [col_apply,col_apply,h]
  rw [E]
  by_cases h : Y.col i = 0
  · rw [h,zero_dotProduct]
  · exact (pos _ h).le

theorem trace_bound (M : Matrix ι ι ℝ) (sym : Mᵀ = M)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    Real.log M.det ≤ M.trace - (Fintype.card ι : ℝ) := by
  let Z := M - 1
  let f (t : ℝ) := Real.log (1 + t • Z).det
  let d (t : ℝ) := trace ((1 + t • Z)⁻¹ * Z)
  have unit (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : IsUnit (1 + t • Z) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    by_contra h
    have H : 0 < (x-y) ⬝ᵥ ((1 + t • Z) *ᵥ (x-y)) :=
      segment M pos t ht _ (sub_ne_zero.mpr h)
    rw [mulVec_sub,he,sub_self,dotProduct_zero] at H
    exact lt_irrefl _ H
  have diff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (d t) t :=
    jacobi Z t (unit t ht)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d (show (0:ℝ)<1 by norm_num)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have hc := Set.Ioo_subset_Icc_self ht
  let A := 1 + t • Z
  let Y := A⁻¹ * Z
  have solve : A * Y = Z :=
    Matrix.mul_nonsing_inv_cancel_left A Z ((Matrix.isUnit_iff_isUnit_det A).mp (unit t hc))
  have s : Zᵀ = Z := by rw [show Z = M-1 from rfl,transpose_sub,sym,transpose_one]
  have low := energy_trace Z A Y s solve (segment M pos t hc)
  have diag := congrArg Matrix.trace solve
  unfold A at diag
  rw [add_mul,one_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul] at diag
  have upper : d t ≤ trace Z := by
    change Y.trace ≤ trace Z
    linarith only [diag,mul_nonneg ht.1.le low]
  rw [h] at upper
  simpa [f,Z,trace_sub,trace_one] using upper

end QD.LogGain
end
end PartGainTrace

-- GainBoard.lean
section PartGainBoard
/-! Identification with the determinant already used by the deletion estimate.
The shifted matrix is strictly positive by the same uniform gap. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

def fullM (x : Label n → ℝ) :=
  shiftedMat (support univ) (prices x) (slacks x) (signed univ univ) (n:ℝ)

def axisM (x : Label n → ℝ) : Matrix (Ax n) (Ax n) ℝ :=
  Matrix.of fun i j => fullM x (.inl i) (.inl j)

theorem full_regular (hx : Fitted x) :
    ∃ C γ, Regular (support univ) (prices x) (slacks x) (signed univ univ) n C γ := by
  obtain ⟨C,c,δ,k,h⟩ := hx.start.valid
  have B := Margins.regular h
  simp only [asFrame,card_univ,Fintype.card_fin] at B
  exact ⟨_,_,B⟩

theorem full_symmetric (hx : Fitted x) : (fullM x)ᵀ = fullM x := by
  obtain ⟨_,_,R⟩ := full_regular hx
  exact shiftedMat_symm R.toParent

theorem full_positive (hx : Fitted x) (y : Label n → ℝ) (hy : y ≠ 0) :
    0 < y ⬝ᵥ (fullM x *ᵥ y) := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have pos : 0 < ∑ i, (y i)^2 := by simpa [dotProduct,sq] using LogGain.dot_pos y hy
  rw [fullM,shiftedMat_mulVec]
  exact (mul_pos R.margin pos).trans_le (R.gap y)

theorem full_block (hx : Fitted x) :
    fullM x = fromBlocks (axisM x) (crossB x) (crossB x)ᵀ (1 + offD x) := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have E (i j : Label n) : fullM x i j =
      (1 : Matrix (Label n) (Label n) ℝ) i j +
      offMatrix (support univ) (prices x) (signed univ univ) (n:ℝ) i j :=
    shiftedMat_entry R.toParent _ _
  have s (i : Diag n) : signed univ univ (.inr i) = 0 := by
    simp [signed,rows,cols,rowTag,colTag]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [E,offMatrix,crossB,s]
  · simp [E,offMatrix,crossB,s]
    exact neighbour_symm _ _ _ _
  · simp [E,offMatrix,offD,s,Matrix.one_apply]

theorem full_trace (hn : 0 < n) (hx : Fitted x) :
    trace (fullM x) = (Fintype.card (Label n) : ℝ) + 1 := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have E (i : Label n) : fullM x i i =
      1 + signed univ univ i * signed univ univ i / (2*(n:ℝ)) := by
    rw [fullM,shiftedMat_entry R.toParent]
    simp [offMatrix,neighbour]
  have sum : (∑ i : Label n, signed univ univ i * signed univ univ i / (2*(n:ℝ))) = 1 := by
    simp [Fintype.sum_sum_type, signed,rows,cols,rowTag,colTag,nsmul_eq_mul]
    have hp : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [trace,diag_apply,E,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum]

end QD.Queens.StartFit
end
end PartGainBoard

-- GainMass.lean
section PartGainMass
/-! No diagonal privacy hypothesis. Each pair of distinct labels has
at most one common cell, even when both label loads are large. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

abbrev Slant (n : ℕ) := Fin (2*n-1)

def meetK (x : Label n → ℝ) : Matrix (Slant n) (Slant n) ℝ :=
  Matrix.of fun i j => offD x (.inl i) (.inr j)

private lemma one_pair (p : Finset (Label n) → ℝ) (i j : Label n) :
    neighbour (support univ) p i j ^ 2 =
    neighbour (support univ) (fun b => p b ^ 2) i j := by
  let T := (star (support univ) i).filter (fun b => j ∈ b.erase i)
  have size : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b hb e he
    obtain ⟨hb, hbj⟩ := mem_filter.mp hb
    obtain ⟨he, hej⟩ := mem_filter.mp he
    obtain ⟨bs,bi⟩ := mem_filter.mp hb
    obtain ⟨es,ei⟩ := mem_filter.mp he
    by_contra hne
    exact (mem_erase.mp hbj).1 (card_le_one.mp ((linear univ).2 b bs e es hne)
      j (mem_inter.mpr ⟨(mem_erase.mp hbj).2,(mem_erase.mp hej).2⟩)
      i (mem_inter.mpr ⟨bi,ei⟩))
  unfold neighbour
  rw [← sum_filter, ← sum_filter]
  change (∑ b ∈ T, p b)^2 = ∑ b ∈ T, p b ^ 2
  rcases eq_empty_or_nonempty T with h|⟨b,hb⟩
  · simp [h]
  · have eq := eq_singleton_iff_unique_mem.mpr ⟨hb,fun _ hy => card_le_one.mp size _ hy _ hb⟩
    simp [eq]

private lemma cross_row (p : Finset (Label n) → ℝ) (i : Ax n) :
    ∑ j : Diag n, neighbour (support univ) p (.inl i) (.inr j) =
    2 * load (support univ) p (.inl i) := by
  unfold neighbour load
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  simp [Fintype.sum_sum_type,labels,two_mul]

theorem cross_mass (x : Label n → ℝ) :
    ∑ i, (crossB x i) ⬝ᵥ (crossB x i) = 4 * sqMass (support univ) (prices x) := by
  simp only [dotProduct,crossB,of_apply,← sq,one_pair,cross_row]
  rw [← mul_sum, Fintype.sum_sum_type]
  let p := fun b => prices x b ^ 2
  change 2 * ((∑ i, load (support univ) p (rowTag i)) +
    ∑ j, load (support univ) p (colTag j)) = 4 * ∑ b ∈ support univ, p b
  simp_rw [load_row,load_col]
  rw [cells, sum_comm (f:=fun j i => p (labels (i,j)))]
  ring

theorem slant_load (p : Finset (Label n) → ℝ) (i : Slant n) :
    (∑ j : Slant n, neighbour (support univ) p (.inr (.inl i)) (.inr (.inr j))) =
    load (support univ) p (.inr (.inl i)) := by
  unfold neighbour load
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  simp [labels]

theorem meet_mass (x : Label n → ℝ) :
    ∑ i, ∑ j, (meetK x i j)^2 = sqMass (support univ) (prices x) := by
  simp only [meetK,offD,of_apply,one_pair,slant_load]
  unfold load star sqMass
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  simp [labels]

end QD.Queens.StartFit
end
end PartGainMass

-- GainBlock.lean
section PartGainBlock
/-! The two diagonal families form a substochastic interaction.
A diagonal has one neighbour per incident square in the other family. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

theorem off_sym (x : Label n → ℝ) : (offD x)ᵀ = offD x := by
  ext i j
  exact neighbour_symm _ _ _ _

theorem off_row (hx : Fitted x) (i : Diag n) : ∑ j, offD x i j ≤ 1 := by
  have E : ∑ j, offD x i j = load (support univ) (prices x) (.inr i) := by
    simp only [offD,of_apply,neighbour,load]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    rcases i with i|i <;> simp [labels] at hi <;> subst i <;>
      simp [Fintype.sum_sum_type,labels]
  rw [E,← hx.balanced (.inr i)]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem off_nonneg (x : Label n → ℝ) (i j : Diag n) : 0 ≤ offD x i j := by
  refine sum_nonneg fun b _ => ite_nonneg ?_ le_rfl
  exact div_nonneg (exp_pos _).le (Nat.cast_nonneg _)

theorem diag_upper (hx : Fitted x) (z : Diag n → ℝ) :
    z ⬝ᵥ ((1 + offD x) *ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
  rw [add_mulVec,one_mulVec,dotProduct_add]
  linarith only [CloitreSharp.signed_row_bound (off_sym x) (off_nonneg x) (off_row hx) z 1
    (by norm_num)]

theorem diag_block (x : Label n → ℝ) :
    1 + offD x = fromBlocks 1 (meetK x) (meetK x)ᵀ 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have zero : offD x (.inl i) (.inl j) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      simp [labels] at hi
      subst i
      simp [labels]
    simp [Matrix.one_apply,zero]
  · simp [meetK]
  · have h : offD x (.inr i) (.inl j) = offD x (.inl j) (.inr i) := neighbour_symm _ _ _ _
    simp [meetK,h]
  · have zero : offD x (.inr i) (.inr j) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      simp [labels] at hi
      subst i
      simp [labels]
    simp [Matrix.one_apply,zero]

end QD.Queens.StartFit
end
end PartGainBlock

-- GainDirection.lean
section PartGainDirection
/-! One explicit test row suffices. The polynomial inequality only
requires a symmetric upper bound and one fixed direction of D. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {ι : Type} [Fintype ι]

theorem row_saving (D : Matrix ι ι ℝ) (sym : Dᵀ = D)
    (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (b v : ι → ℝ) (fixed : D *ᵥ v = v) (c : ℝ) :
    let w := ((1:ℝ)/2) • (b + c • v)
    b ⬝ᵥ b + 2*c*(b ⬝ᵥ v) - c^2*(v ⬝ᵥ v) ≤
      2 * (2*(b ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
  dsimp only
  have swap : v ⬝ᵥ (D *ᵥ b) = b ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,fixed,dotProduct_comm]
  have h := hi (b - c • v)
  simp only [mulVec_add,mulVec_sub,mulVec_smul,fixed,sub_dotProduct,dotProduct_sub,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,swap,
    dotProduct_comm v b] at h ⊢
  linarith only [h]

open CloitreSharp in
theorem row_witness {n i : ℕ} (hn : 2 ≤ n) (D : Matrix ι ι ℝ) (sym : Dᵀ = D)
    (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (b v : ι → ℝ) (fixed : D *ᵥ v = v)
    (moment : b ⬝ᵥ v = 2*x n i) (length : v ⬝ᵥ v = 4*d n i) :
    ∃ w, b ⬝ᵥ b + (x n i)^2 / d n i ≤
      2 * (2*(b ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
  have lower := row_saving D sym hi b v fixed (x n i / (2*d n i))
  dsimp only at lower
  rw [moment,length] at lower
  refine ⟨_,le_trans ?_ lower⟩
  have hp := d_pos hn i
  field_simp
  linarith

end QD.LogGain

namespace QD.Queens.StartFit
open Matrix Finset

def projectedSum (n : ℕ) :=
  ∑ i ∈ range n, (CloitreSharp.x n i)^2 / CloitreSharp.d n i

theorem both_projections (n : ℕ) :
    ∑ a : Ax n, (CloitreSharp.x n (Sum.elim Fin.val Fin.val a))^2 /
       CloitreSharp.d n (Sum.elim Fin.val Fin.val a) = 2 * projectedSum n := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,projectedSum,two_mul]
  rw [← Fin.sum_univ_eq_sum_range]

end QD.Queens.StartFit
end
end PartGainDirection

-- GainOdd.lean
section PartGainOdd
/-! Opposite axis signs give the same geometric moment. Truncate each odd
coordinate only beyond the furthest incident diagonal of that axis. -/

noncomputable section
namespace QD.Queens.StartFit
open Matrix Finset
variable {n : ℕ}

private def tickRight (n h k : ℕ) : ℝ :=
  if n ≤ k ∧ k < n+h then (k:ℝ) + 1 - n else 0

private def tick (n h : ℕ) (k : Fin (2*n-1)) : ℝ :=
  tickRight n h k.val - tickRight n h k.rev.val

private theorem tick_rev (h : ℕ) (k : Fin (2*n-1)) :
    tick n h k.rev = -tick n h k := by
  simp [tick]

private theorem tick_on (h : ℕ) (k : Fin (2*n-1))
    (hl : n ≤ k.val + h + 1) (hr : k.val < n + h) :
    tick n h k = (k.val:ℝ) + 1 - n := by
  have E : (k.rev.val:ℝ) + k.val + 2 = 2 * (n:ℝ) := by
    exact_mod_cast (show k.rev.val + k.val + 2 = 2*n by simp only [Fin.val_rev]; omega)
  unfold tick tickRight
  have R : k.rev.val < n + h := by simp only [Fin.val_rev]; omega
  by_cases a : n ≤ k.val
  · have b : ¬ n ≤ k.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_pos ⟨a,hr⟩,if_neg (by tauto),sub_zero]
  by_cases b : n ≤ k.rev.val
  · rw [if_neg (by tauto),if_pos ⟨b,R⟩]
    linarith
  have c : (k.val:ℝ) + 1 = n := by
    exact_mod_cast (show k.val + 1 = n by simp only [Fin.val_rev] at b; omega)
  rw [if_neg (by tauto),if_neg (by tauto)]
  linarith

private theorem right_squared (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) :
    (∑ k : Fin (2*n-1), (tickRight n h k.val)^2) = CloitreSharp.sqSum h := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (tickRight n h k)^2),
      show 2*n-1=n+(n-1) by omega,sum_range_add]
  have first : (∑ k ∈ range n, (tickRight n h k)^2) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [tickRight,not_le.mpr (mem_range.mp hk)]
  rw [first,zero_add,← sum_subset (range_mono hh) (f := fun k => (tickRight n h (n+k))^2) ?_]
  · apply sum_congr rfl
    intro k hk
    rw [tickRight,if_pos (show n ≤ n+k ∧ n+k<n+h by have := mem_range.mp hk; omega),Nat.cast_add]
    ring
  · intro k _ hk
    simp [tickRight,mem_range] at hk ⊢
    exact fun hk' => False.elim ((not_lt.mpr hk) hk')

private theorem tick_squared (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) :
    (∑ k : Fin (2*n-1), (tick n h k)^2) = 2 * CloitreSharp.sqSum h := by
  have pair (k : Fin (2*n-1)) :
      tick n h k ^ 2 = tickRight n h k.val ^ 2 + tickRight n h k.rev.val ^ 2 := by
    unfold tick
    by_cases a : n ≤ k.val
    · have b : ¬ n ≤ k.rev.val := by simp only [Fin.val_rev]; omega
      have r : tickRight n h k.rev.val = 0 := if_neg (by tauto)
      rw [r,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp [tickRight,a]
  simp_rw [pair]
  have e : (∑ k : Fin (2*n-1), (tickRight n h k.rev.val)^2) =
      ∑ k : Fin (2*n-1), (tickRight n h k.val)^2 :=
    Equiv.sum_comp Fin.revPerm (fun k => (tickRight n h k.val)^2)
  rw [sum_add_distrib,e,right_squared hn h hh,two_mul]

private def oddV (n h : ℕ) (sgn : ℝ) : Diag n → ℝ
  | .inl k => sgn * tick n h k
  | .inr k => tick n h k

private theorem odd_norm (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) {s : ℝ} (hs : s^2 = 1) :
    oddV n h s ⬝ᵥ oddV n h s = 4 * CloitreSharp.sqSum h := by
  simp only [dotProduct,Diag,Fintype.sum_sum_type,oddV,← sq,mul_pow,hs,one_mul,
    tick_squared hn h hh]
  ring

private theorem odd_pair (x : Label n → ℝ) (v : Diag n → ℝ) (l : Label n) :
    (∑ j : Diag n, neighbour (support univ) (prices x) l (.inr j) * v j) =
      ∑ i, ∑ j, if l ∈ labels (i,j) then prices x (labels (i,j)) *
        (v (.inl (diff (i,j))) + v (.inr (plus (i,j))) - Sum.elim (fun _ => 0) v l) else 0 := by
  let z : Label n → ℝ := Sum.elim (fun _ => 0) v
  have E := neighbourEval (support univ) (prices x) l z
  have A (b : Finset (Label n)) (_hb : b ∈ support univ) :
      (if l ∈ b then prices x b * (∑ k ∈ b.erase l, z k) else 0) =
      (if l ∈ b then prices x b * ((∑ k ∈ b, z k) - z l) else 0) := by
    by_cases h : l ∈ b
    · rw [sum_erase_eq_sub h]
    · rw [if_neg h,if_neg h]
  rw [star,sum_filter,sum_congr rfl A,cells] at E
  have B (i j : Fin n) : (∑ k ∈ labels (i,j), z k) =
      v (.inl (diff (i,j))) + v (.inr (plus (i,j))) := by
    simp [labels,z]
  simp only [B,Label,Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,mul_zero,
    sum_const_zero,zero_add] at E
  rw [Fintype.sum_sum_type]
  exact E

private theorem fixed_diff (x : Label n → ℝ) (h : ℕ) (s : ℝ) (l : Fin (2*n-1)) :
    (offD x *ᵥ oddV n h s) (.inl l) =
      ∑ i, ∑ j, if l = diff (i,j) then prices x (labels (i,j)) * tick n h (plus (i,j)) else 0 := by
  simp only [offD,mulVec,dotProduct,of_apply,odd_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : l = diff (i,j)
  · subst l
    simp [labels,oddV]
  · simp [labels,a]

private theorem fixed_plus (x : Label n → ℝ) (h : ℕ) (s : ℝ) (l : Fin (2*n-1)) :
    (offD x *ᵥ oddV n h s) (.inr l) =
      ∑ i, ∑ j, if l = plus (i,j) then prices x (labels (i,j)) * (s * tick n h (diff (i,j))) else 0 := by
  simp only [offD,mulVec,dotProduct,of_apply,odd_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : l = plus (i,j)
  · subst l
    simp [labels,oddV]
  · simp [labels,a]

private theorem odd_fixed (hn : 2 ≤ n) {x : Label n → ℝ} (hx : Fitted x) (h : ℕ) (s : ℝ) :
    (1+offD x) *ᵥ oddV n h s = oddV n h s := by
  suffices z : offD x *ᵥ oddV n h s = 0 by rw [add_mulVec,one_mulVec,z,add_zero]
  have sym := sym_prices (by omega : 0 < n) hx
  funext l
  rcases l with l|l
  · rw [Pi.zero_apply,fixed_diff]
    let F (i j : Fin n) :=
      if l = diff (i,j) then prices x (labels (i,j)) * tick n h (plus (i,j)) else 0
    have pair (i j : Fin n) : F i j = -F j.rev i.rev := by
      have d : diff (i,j) = diff (j.rev,i.rev) := by
        ext
        simp only [diff,Fin.val_rev]
        omega
      have p : (plus (i,j)).rev = plus (j.rev,i.rev) := by
        ext
        simp only [plus,Fin.val_rev]
        omega
      unfold F
      rw [←d,←p,tick_rev,(sym i j).2]
      split <;> ring
    have e : (∑ i, ∑ j, F i j) = -∑ i, ∑ j, F i j := by
      conv_lhs => rw [sum_comm]
      rw [←sum_neg_distrib]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
      rw [←sum_neg_distrib]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun i => pair i j
    change (∑ i, ∑ j, F i j) = 0
    linarith
  · rw [Pi.zero_apply,fixed_plus]
    let F (i j : Fin n) :=
      if l = plus (i,j) then prices x (labels (i,j)) * (s * tick n h (diff (i,j))) else 0
    have pair (i j : Fin n) : F i j = -F j i := by
      have d : (diff (i,j)).rev = diff (j,i) := by
        ext
        simp only [diff,Fin.val_rev]
        omega
      have p : plus (i,j) = plus (j,i) := by
        ext
        simp only [plus]
        omega
      unfold F
      rw [←d,←p,tick_rev,(sym i j).1]
      split <;> ring
    have e : (∑ i, ∑ j, F i j) = -∑ i, ∑ j, F i j := by
      conv_lhs => rw [sum_comm]
      rw [←sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i _ => pair i j
    change (∑ i, ∑ j, F i j) = 0
    linarith

private theorem odd_row (i j : Fin n) (h : ℕ) (hi : h = max i.val (n-1-i.val)) :
    oddV n h 1 (.inl (diff (i,j))) + oddV n h 1 (.inr (plus (i,j))) =
      2 * CloitreSharp.x n i.val := by
  simp only [oddV,one_mul]
  rw [tick_on h _ (by simp only [diff]; omega) (by simp only [diff]; omega),
      tick_on h _ (by simp only [plus]; omega) (by simp only [plus]; omega)]
  simp only [diff,plus,CloitreSharp.x,Nat.cast_add,Nat.cast_sub (show j.val ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  ring

private theorem odd_col (i j : Fin n) (h : ℕ) (hj : h = max j.val (n-1-j.val)) :
    oddV n h (-1) (.inl (diff (i,j))) + oddV n h (-1) (.inr (plus (i,j))) =
      2 * CloitreSharp.x n j.val := by
  simp only [oddV]
  rw [tick_on h _ (by simp only [diff]; omega) (by simp only [diff]; omega),
      tick_on h _ (by simp only [plus]; omega) (by simp only [plus]; omega)]
  simp only [diff,plus,CloitreSharp.x,Nat.cast_add,Nat.cast_sub (show j.val ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  ring

private theorem odd_moment {x : Label n → ℝ} (hx : Fitted x) (a : Ax n)
    (v : Diag n → ℝ) (t : ℝ)
    (he : ∀ i j : Fin n, Sum.inl a ∈ labels (i,j) →
      v (.inl (diff (i,j))) + v (.inr (plus (i,j))) = t) :
    (crossB x a) ⬝ᵥ v = t := by
  have E : load (support univ) (prices x) (.inl a) = 1 := by
    simpa [slacks] using hx.balanced (.inl a)
  simp only [dotProduct,crossB,of_apply,odd_pair,Sum.elim_inl,sub_zero]
  refine Eq.trans ?_ (show load (support univ) (prices x) (.inl a) * t = t by rw [E,one_mul])
  rw [load_xy,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : Sum.inl a ∈ labels (i,j)
  · rw [if_pos e,if_pos e,he i j e]
  · rw [if_neg e,if_neg e,zero_mul]

theorem odd_data (hn : 2 ≤ n) {x : Label n → ℝ} (hx : Fitted x) (a : Ax n) :
    ∃ v : Diag n → ℝ, (1 + offD x) *ᵥ v = v ∧ (crossB x a) ⬝ᵥ v =
      2 * CloitreSharp.x n (Sum.elim Fin.val Fin.val a) ∧
      v ⬝ᵥ v = 4 * CloitreSharp.d n (Sum.elim Fin.val Fin.val a) := by
  rcases a with a|a
  · let h := max a.val (n-1-a.val)
    refine ⟨oddV n h 1,odd_fixed hn hx _ _,odd_moment hx _ _ _ ?_,
      odd_norm hn h (by unfold h; omega) (by norm_num)⟩
    intro i j e
    simp [labels] at e
    subst i
    exact odd_row a j h rfl
  · let h := max a.val (n-1-a.val)
    refine ⟨oddV n h (-1),odd_fixed hn hx _ _,odd_moment hx _ _ _ ?_,
      odd_norm hn h (by unfold h; omega) (by norm_num)⟩
    intro i j e
    simp [labels] at e
    subst j
    exact odd_col i a h rfl

end QD.Queens.StartFit
end
end PartGainOdd

-- GainCongr.lean
section PartGainCongr
/-! A determinant-preserving congruence before applying the trace bound. -/

noncomputable section
namespace QD.LogGain
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem congr_bound (M J : Matrix ι ι ℝ) (sym : Mᵀ = M)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) (unit : J.det = 1) :
    Real.log M.det ≤ (J * M * Jᵀ).trace - (Fintype.card ι : ℝ) := by
  have inv : IsUnit Jᵀ := (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose,unit]; exact isUnit_one)
  have S : (J * M * Jᵀ)ᵀ = J * M * Jᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  have P (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ ((J * M * Jᵀ) *ᵥ x) := by
    have ne : Jᵀ *ᵥ x ≠ 0 := by
      intro h
      exact hx (mulVec_injective_iff_isUnit.mpr inv (h.trans (mulVec_zero _).symm))
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact pos _ ne
  have h := trace_bound _ S P
  rwa [det_mul,det_mul,det_transpose,unit,one_mul,mul_one] at h

end QD.LogGain
end
end PartGainCongr

-- GainShear.lean
section PartGainShear
/-! A triangular congruence with an explicit row-by-row trace reduction.
The two diagonal families are treated by a second application of the same identity. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {α ι : Type} [Fintype α] [Fintype ι]

private lemma trace_blocks (A : Matrix α α ℝ) (B : Matrix α ι ℝ)
    (C : Matrix ι α ℝ) (D : Matrix ι ι ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  rfl

private lemma trace_pair (B W : Matrix α ι ℝ) :
    (B * Wᵀ).trace = ∑ a, (B a) ⬝ᵥ (W a) := by
  rfl

private lemma trace_quad (W : Matrix α ι ℝ) (D : Matrix ι ι ℝ) :
    (W * D * Wᵀ).trace = ∑ a, (W a) ⬝ᵥ (D *ᵥ W a) := by
  rw [Matrix.mul_assoc]
  rfl

variable [DecidableEq α]

private lemma block_shear (A : Matrix α α ℝ) (B W : Matrix α ι ℝ) (D H : Matrix ι ι ℝ) :
    let T := fromBlocks 1 (-W) 0 H
    (T * fromBlocks A B Bᵀ D * Tᵀ).trace =
      A.trace + (H * D * Hᵀ).trace -
        ∑ a, (2 * ((B a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ (D *ᵥ W a))) := by
  dsimp only
  simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    zero_add, trace_blocks, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    trace_add, trace_neg, trace_quad]
  simp only [trace_pair, sum_sub_distrib, ← mul_sum]
  have h : (∑ a, W a ⬝ᵥ B a) = ∑ a, B a ⬝ᵥ W a :=
    sum_congr rfl fun a _ => dotProduct_comm (W a) (B a)
  rw [h]
  ring

variable [DecidableEq ι]

private lemma diag_shear (D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (K : Matrix ι ι ℝ)
    (hd : D = fromBlocks 1 K Kᵀ 1) :
    let H := fromBlocks 1 (-K) 0 1
    (H * D * Hᵀ).trace = D.trace - (∑ i, ∑ j, (K i j)^2) := by
  dsimp only
  rw [hd, block_shear, trace_blocks]
  simp only [transpose_one, Matrix.one_mul, one_mulVec]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * (K i ⬝ᵥ K i) - K i ⬝ᵥ K i = K i ⬝ᵥ K i by ring]
  simp only [dotProduct, sq]

theorem shear (M : Matrix (α ⊕ (ι ⊕ ι)) (α ⊕ (ι ⊕ ι)) ℝ) (A : Matrix α α ℝ)
    (B W : Matrix α (ι ⊕ ι) ℝ) (D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (K : Matrix ι ι ℝ)
    (hm : M = fromBlocks A B Bᵀ D) (hd : D = fromBlocks 1 K Kᵀ 1) :
    ∃ J : Matrix (α ⊕ (ι ⊕ ι)) (α ⊕ (ι ⊕ ι)) ℝ,
      J.det = 1 ∧ (J * M * Jᵀ).trace = M.trace - (∑ i, ∑ j, (K i j)^2) -
        ∑ a, (2 * ((B a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ (D *ᵥ W a))) := by
  refine ⟨fromBlocks 1 (-W) 0 (fromBlocks 1 (-K) 0 1), ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul]
  · rw [hm, block_shear, diag_shear D K hd, trace_blocks]
    ring

end QD.LogGain
end
end PartGainShear

-- GainFull.lean
section PartGainFull
/-! No matrix estimate remains as a hypothesis on the fitted board. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

theorem axis_saving (hn : 2 ≤ n) (hx : Fitted x) :
    ∃ W : Matrix (Ax n) (Diag n) ℝ,
      2 * sqMass (support univ) (prices x) + projectedSum n ≤
      ∑ a, (2 * ((crossB x a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ ((1 + offD x) *ᵥ W a))) := by
  let D := 1 + offD x
  have sym : Dᵀ = D := by rw [show D = 1 + offD x from rfl,transpose_add,transpose_one,off_sym]
  have step (a : Ax n) : ∃ w, crossB x a ⬝ᵥ crossB x a +
      (CloitreSharp.x n (Sum.elim Fin.val Fin.val a))^2 /
        CloitreSharp.d n (Sum.elim Fin.val Fin.val a) ≤
      2 * (2 * (crossB x a ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
    obtain ⟨v,f,m,l⟩ := odd_data hn hx a
    exact LogGain.row_witness hn D sym (diag_upper hx) (crossB x a) v f m l
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice step
  refine ⟨Matrix.of w,?_⟩
  have sum := sum_le_sum (s:=univ) (fun a _ => hw a)
  rw [sum_add_distrib,cross_mass,both_projections,← mul_sum] at sum
  change 2 * sqMass (support univ) (prices x) + projectedSum n ≤
      ∑ a, (2 * ((crossB x a) ⬝ᵥ (w a)) - ((w a) ⬝ᵥ (D *ᵥ w a)))
  linarith only [sum]

theorem projected_logdet (hn : 2 ≤ n) (hx : Fitted x) :
    Real.log (fullM x).det ≤ 1 - 3*sqMass (support univ) (prices x) - projectedSum n := by
  obtain ⟨W,hw⟩ := axis_saving hn hx
  obtain ⟨J,u,t⟩ := LogGain.shear (fullM x) (axisM x) (crossB x) W
    (1+offD x) (meetK x) (full_block hx) (diag_block x)
  have bound := LogGain.congr_bound (fullM x) J (full_symmetric hx) (full_positive hx) u
  rw [t,full_trace (by omega) hx,meet_mass] at bound
  linarith only [bound,hw]

theorem fitted_logdet (hn : 2 ≤ n) (hx : Fitted x) :
    Real.log (fullM x).det ≤ 3/5 - 3*sqMass (support univ) (prices x) := by
  have lower : (2:ℝ)/5 ≤ projectedSum n := CloitreSharp.projection hn
  linarith only [lower,projected_logdet hn hx]

end QD.Queens.StartFit
end
end PartGainFull

-- Reference
/-!
A full-board reference for the price fit, without a congruence condition on n.
The label system and the five inequalities are the ones in the A000170 proof
(https://github.com/lefttosolve2/open-math-agents/pull/407593).
The table below and its extension replace the four-band trial construction.
-/
namespace QD.Queens.StartFit
open Finset
namespace TrialSeven

/-- Entries in units of 1/(90 n). Both diagonal families are read from this table. -/
private def mat : Fin 7 → Fin 7 → ℕ :=
  ![![65,88,108,108,108,88,65],
    ![88,66,108,106,108,66,88],
    ![108,108,72,54,72,108,108],
    ![108,106,54,94,54,106,108],
    ![108,108,72,54,72,108,108],
    ![88,66,108,106,108,66,88],
    ![65,88,108,108,108,88,65]]

private theorem matBounds : ∀ i j, 18 ≤ mat i j ∧ mat i j ≤ 108 := by decide +kernel
private theorem matSymm : ∀ i j, mat i j = mat j i := by decide +kernel
private theorem matRow : ∀ i, ∑ j, mat i j = 630 := by decide +kernel

/-- The extra diagonals outside the range 0,...,12 have zero mass. -/
private theorem matDiag (d : ℕ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val + j.val = d then mat i j else 0) ≤ 500 := by
  have tab : ∀ k : Fin 13,
      (∑ i : Fin 7, ∑ j : Fin 7, if i.val + j.val = k.val then mat i j else 0) ≤ 500 := by
    decide +kernel
  by_cases hd : d < 13
  · exact tab ⟨d,hd⟩
  · have ne (i j : Fin 7) : i.val + j.val ≠ d := by omega
    simp [ne]

private theorem matDiff (d : ℕ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i.val + j.rev.val = d then mat i j else 0) ≤ 500 := by
  have sym : ∀ i j, mat i j = mat i j.rev := by decide +kernel
  refine le_trans (le_of_eq ?_) (matDiag d)
  refine sum_congr rfl fun i _ => Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  change _ = if i.val + j.rev.val = d then mat i j.rev else 0
  rw [sym i j]

private abbrev Pieces (b s : ℕ) := (Fin 7 × Fin b) ⊕ Fin s
private def board (b s : ℕ) : Pieces b s ≃ Fin (7*b+s) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin s))).trans finSumFinEquiv

variable {b s : ℕ}

private def wt : Pieces b s → Pieces b s → ℕ
  | .inl x, .inl y => mat x.1 y.1
  | _, _ => 90

private def cost (b s : ℕ) (i j : Fin (7*b+s)) :=
  wt ((board b s).symm i) ((board b s).symm j)

private theorem costBounds (i j : Fin (7*b+s)) :
    18 ≤ cost b s i j ∧ cost b s i j ≤ 108 := by
  unfold cost
  cases (board b s).symm i <;> cases (board b s).symm j
  · exact matBounds _ _
  all_goals exact (show (18 : ℕ) ≤ 90 ∧ 90 ≤ 108 by decide)

private theorem costSymm (i j : Fin (7*b+s)) : cost b s i j = cost b s j i := by
  unfold cost
  cases (board b s).symm i <;> cases (board b s).symm j
  · exact matSymm _ _
  all_goals rfl

private theorem piecesSum (f : Fin (7*b+s) → ℕ) :
    (∑ i, f i) =
    (∑ x : Fin 7 × Fin b, f (board b s (.inl x))) +
    (∑ y : Fin s, f (board b s (.inr y))) := by
  rw [← Equiv.sum_comp (board b s) f, Fintype.sum_sum_type]

private theorem costRow (i : Fin (7*b+s)) : ∑ j, cost b s i j = 90 * (7*b+s) := by
  rw [piecesSum, Fintype.sum_prod_type]
  simp only [cost, Equiv.symm_apply_apply]
  cases (board b s).symm i <;>
    simp only [wt, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, matRow] <;>
    ring

private theorem singletonBound {ι : Type} [Fintype ι] (A : ι → Prop) [DecidablePred A]
    (M : ℕ) (hu : ∀ i j, A i → A j → i = j) :
    (∑ i, if A i then M else 0) ≤ M := by
  by_cases h : ∃ i, A i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i), if_pos hi]
    intro j _ hj
    exact if_neg fun h' => hj (hu j i h' hi)
  · push Not at h
    simp [h]

private theorem uniqRow {n : ℕ} (l : Diag n) (i j k : Fin n)
    (hj : Sum.inr l ∈ labels (i,j)) (hk : Sum.inr l ∈ labels (i,k)) : j = k := by
  rcases l with l|l <;> simp [labels,Fin.ext_iff,diff,plus] at hj hk ⊢ <;> omega

private theorem uniqCol {n : ℕ} (l : Diag n) (i j k : Fin n)
    (hj : Sum.inr l ∈ labels (j,i)) (hk : Sum.inr l ∈ labels (k,i)) : j = k := by
  rcases l with l|l <;> simp [labels,Fin.ext_iff,diff,plus] at hj hk ⊢ <;> omega

private abbrev core (s : ℕ) (i : Fin 7) (α : Fin b) :=
  board b s (.inl (i, α))

private theorem coreVal (i : Fin 7) (α : Fin b) : (core s i α).val = α.val + b*i.val := rfl

/-- Fixing the residue of the row leaves just one possible coarse diagonal.
The difference index includes the shift by s from the outer columns. -/
private theorem slice (l : Diag (7*b+s)) (α : Fin b) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ β : Fin b,
        if Sum.inr l ∈ labels (core s i α, core s j β) then mat i j else 0) ≤ 500 := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le α.val) α.isLt
  obtain ⟨D,d,upper,hit⟩ : ∃ (D : Fin 7 → Fin 7 → ℕ) (d : ℕ),
      (∑ i, ∑ j, if D i j = d then mat i j else 0) ≤ 500 ∧
      (∀ i j (β : Fin b), Sum.inr l ∈ labels (core s i α, core s j β) → D i j = d) := by
    rcases l with l|l
    · refine ⟨fun i j => i.val + j.rev.val, (l.val-α.val-s)/b, matDiff _, ?_⟩
      intro i j β h
      simp [labels, Fin.ext_iff, diff, coreVal] at h
      have eq : b*j.val + b*j.rev.val = b*6 := by
        rw [← mul_add, show j.val+j.rev.val=6 by simp only [Fin.val_rev]; omega]
      have he : l.val-α.val-s = (b-1-β.val) + b*(i.val+j.rev.val) := by
        rw [Nat.mul_add b i.val _]
        omega
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
    · refine ⟨fun i j => i.val + j.val, (l.val-α.val)/b, matDiag _, ?_⟩
      intro i j β h
      simp [labels, Fin.ext_iff, plus, coreVal] at h
      have he : l.val-α.val = β.val + b*(i.val+j.val) := by rw [Nat.mul_add b i.val _]; omega
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt β.isLt, zero_add]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) upper
  by_cases he : D i j = d
  · rw [if_pos he]
    apply singletonBound
    intro u v hu hv
    have e := uniqRow l _ _ _ hu hv
    exact congrArg Prod.snd (Sum.inl.inj ((board b s).injective e))
  · have h (β : Fin b) : Sum.inr l ∉ labels (core s i α, core s j β) :=
      fun hm => he (hit i j β hm)
    simp [h,he]

private theorem coreMass (l : Diag (7*b+s)) :
    (∑ x : Fin 7 × Fin b, ∑ y : Fin 7 × Fin b,
      if Sum.inr l ∈ labels (board b s (.inl x),board b s (.inl y))
      then mat x.1 y.1 else 0) ≤ b*500 := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := univ) (fun α _ => slice l α)

private theorem mass (l : Diag (7*b+s)) :
    (∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then cost b s i j else 0) ≤ b*500 + 180*s := by
  rw [piecesSum]
  have tail : (∑ z : Fin s, ∑ j,
      if Sum.inr l ∈ labels (board b s (.inr z),j) then cost b s (board b s (.inr z)) j else 0)
      ≤ s*90 := by
    simp only [cost, Equiv.symm_apply_apply, wt]
    have h (z : Fin s) := singletonBound (fun j => Sum.inr l ∈ labels (board b s (.inr z),j))
      90 (uniqRow l (board b s (.inr z)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (s := univ) (fun z _ => h z)
  rw [show b*500 + 180*s = (b*500 + s*90) + s*90 by omega]
  refine add_le_add ?_ tail
  simp_rw [piecesSum (b:=b) (s:=s)]
  rw [sum_add_distrib]
  simp only [cost, Equiv.symm_apply_apply, wt]
  refine add_le_add (coreMass l) ?_
  rw [sum_comm]
  have h (z : Fin s) : (∑ x : Fin 7 × Fin b,
      if Sum.inr l ∈ labels (board b s (.inl x),board b s (.inr z)) then 90 else 0) ≤ 90 := by
    apply singletonBound
    intro x y hx hy
    exact Sum.inl.inj ((board b s).injective (uniqCol l _ _ _ hx hy))
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := univ) (fun z _ => h z)

private theorem buildTrial (b s : ℕ) (h : 1224 ≤ 7*b+s) (hs : s < 7) :
    ∃ W : Fin (7*b+s) → Fin (7*b+s) → ℝ, Reference W := by
  let n := 7*b+s
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold n; omega)
  let W (i j : Fin n) : ℝ := (cost b s i j : ℝ) / (90*(n:ℝ))
  have scale (i j : Fin n) : (n:ℝ)*W i j = (cost b s i j : ℝ)/90 := by
    unfold W
    field_simp
  have row (i : Fin n) : ∑ j, W i j = 1 := by
    unfold W
    rw [← sum_div, ← Nat.cast_sum, costRow, Nat.cast_mul, Nat.cast_ofNat]
    exact div_self (by positivity : 90 * (n : ℝ) ≠ 0)
  refine ⟨W,⟨?_,?_,row,?_,?_⟩⟩
  · intro i j
    rw [scale]
    have hlow : (18:ℝ) ≤ cost b s i j := by exact_mod_cast (costBounds i j).1
    linarith
  · intro i j
    rw [scale]
    have hupp : (cost b s i j:ℝ) ≤ 108 := by exact_mod_cast (costBounds i j).2
    linarith
  · intro j
    refine Eq.trans ?_ (row j)
    exact sum_congr rfl fun i _ => by unfold W; rw [costSymm]
  · intro l
    have e (i j : Fin n) : (if Sum.inr l ∈ labels (i,j) then W i j else 0) =
        ((if Sum.inr l ∈ labels (i,j) then cost b s i j else 0 : ℕ) : ℝ) / (90*(n:ℝ)) := by
      split <;> simp [W]
    have bound : (∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then cost b s i j else 0) ≤ 72*n :=
      le_trans (mass l) (by unfold n; omega)
    simp only [e, ← sum_div, ← Nat.cast_sum]
    rw [div_le_iff₀ (by positivity : 0 < 90*(n:ℝ))]
    have hreal := Nat.cast_le (α := ℝ) |>.mpr bound
    rw [Nat.cast_mul, Nat.cast_ofNat] at hreal
    linarith only [hreal]

end TrialSeven

/-- A uniformly bounded reference with diagonal slack 1/5 for all n ≥ 1224. -/
theorem trialAll {n : ℕ} (hn : 1224 ≤ n) : ∃ W : Fin n → Fin n → ℝ, Reference W := by
  have eq : n = 7*(n/7)+n%7 := by omega
  generalize hb : n/7 = b at eq
  generalize hs : n%7 = s at eq
  have hs' : s < 7 := by omega
  subst n
  exact TrialSeven.buildTrial b s hn hs'

end QD.Queens.StartFit

-- FitAll
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}
theorem fittedAllOrders (h : 1224 ≤ n) :
    ∃ x : Label n → ℝ, Fitted x := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 2 ≤ n := by omega
  obtain ⟨W,ref⟩ := trialAll h
  obtain ⟨x,eq,opt⟩ := existsMinimum ref hn'
  have bal := stationary x opt
  have b := sublevel ref hn' x ((opt _).trans (zeroCost hn'))
  obtain ⟨h,g⟩ := means hn' x eq (axesCost x b)
  have lows : -(25/2)*(n:ℝ) ≤ rowSum x ∧ -(25/2)*(n:ℝ) ≤ colSum x := by
    simp only [neg_mul]
    exact ⟨(abs_le.mp h).1,(abs_le.mp g).1⟩
  have bounds := uniform hn x bal lows (diagBound hn' x b)
  exact ⟨x,eq,opt,bal,bounds,full h2 x bal bounds,reference_eq h2 x bal⟩

end QD.Queens.StartFit

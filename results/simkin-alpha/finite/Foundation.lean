module
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/-!
Ordinary queens. Substrate of the lower estimate, ported from the H2 step of R3.
R3 and the finite entropy program: @bigdegenenergy, open-math-agents PR 302411.
A000170 and full-board deletion estimates: @gabrielareto, PR 407593.
https://github.com/lefttosolve2/open-math-agents/pull/407593
Source: https://github.com/lefttosolve2/open-math-agents/blob/65b75daeed14ce2424f0cb5ac9b087a19aa6dd02/proofs/oeis-a000170.lean
The count definition is from statements/oeis-a000170.lean by @Dugongue
with Claude Code. The conjecture is due to Benoit Cloitre.
Original research project of Gabriel Arellano with OpenAI systems. The
direction and choice of prior work are his. AI systems developed and wrote
the mathematical and formal arguments. No independent human verification
is claimed. Background: Michael Simkin, Advances in Mathematics 427 (2023),
109127, Theorem 1.1. https://arxiv.org/abs/2107.13460
Apache-2.0. Modified from the above sources. Only the lower-bound development is adapted here.
-/
-- QCore
namespace OMA.S_oeis_a000170

open Filter

/-- Placements of `n` nonattacking queens. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}

end OMA.S_oeis_a000170
-- Base.lean
section PartBase
/-! A cell is the finite set of its four labels. A board can be any residual support. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι]

abbrev Board (ι : Type) := Finset (Finset ι)
def LinearBoard (S : Board ι) : Prop :=
  (∀ b ∈ S, b.card = 4) ∧ (∀ b ∈ S, ∀ e ∈ S, b ≠ e → (b ∩ e).card ≤ 1)

def star (S : Board ι) (i : ι) := S.filter fun b => i ∈ b
def kept (S : Board ι) (e : Finset ι) := S.filter fun b => Disjoint b e
def lost (S : Board ι) (e : Finset ι) := S.filter fun b => ¬ Disjoint b e
def load (S : Board ι) (p : Finset ι → ℝ) (i : ι) := ∑ b ∈ star S i, p b
def along (x : ι → ℝ) (b : Finset ι) := ∑ i ∈ b, x i
def update (p : Finset ι → ℝ) (x : ι → ℝ) (b : Finset ι) := p b * exp (along x b)
def balance (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) : Prop :=
  ∀ i, s i + load S p i = 1

end QD
end
end PartBase

-- Operators.lean
section PartOperators
/-! Full parent coordinates are retained for the fixed point. Only surviving
labels are interpreted in the child. The gauge may be any multiple of the
signed axis vector. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι]

def action (S : Board ι) (p : Finset ι → ℝ) (s x : ι → ℝ) (i : ι) :=
  s i * x i + ∑ b ∈ star S i, p b * along x b

def chi (e : Finset ι) (i : ι) : ℝ := if i ∈ e then 1 else 0

def source (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (i : ι) :=
  if i ∈ e then 3*p e else load (lost S e) p i

def remExp (x : ℝ) := exp x - 1 - x

def rhs (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι)
    (x : ι → ℝ) (i : ι) :=
  if i ∈ e then 3*p e else
    load (lost S e) p i + (∑ b ∈ star (lost S e) i, p b * along x b) -
    s i * remExp (x i) - ∑ b ∈ star (kept S e) i, p b * remExp (along x b)

variable [Fintype ι]

def shifted (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (x : ι → ℝ) (i : ι) :=
  action S p s x i + g i * ((∑ j, g j * x j) / (2*m))

structure Solver (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m K : ℝ) where
  V : (ι → ℝ) → ι → ℝ
  solve : ∀ y, shifted S p s g m (V y) = y
  lip : ∀ y z : ι → ℝ, ∀ d : ℝ, 0 ≤ d → (∀ i, |y i-z i| ≤ d) →
    ∀ i, |V y i-V z i| ≤ K*d
  zero : V 0 = 0

structure Parent (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m ρ : ℝ) : Prop where
  lin : LinearBoard S
  bal : balance S p s
  slack : ∀ i, 0 ≤ s i
  weights : ∀ b ∈ S, 0 ≤ p b ∧ p b ≤ ρ
  total : ∑ b ∈ S, p b = m
  axes : ∀ b ∈ S, along g b = 0
  gauge : ∀ i, s i * g i = 0

end QD
end
end PartOperators

-- Geometry.lean
section PartGeometry
/-! Ordinary queens as a finite linear four-uniform hypergraph.
Rows and columns are distinct label families, as are the two ordinary,
nonperiodic diagonal directions. Every support, including a residual
support with missing cells, is permitted. -/
namespace QD
open Finset
namespace Queens
variable {n : ℕ}

abbrev Square (n : ℕ) := Fin n × Fin n
abbrev Label (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ (Fin (2*n-1) ⊕ Fin (2*n-1))

def diff (x : Square n) : Fin (2*n-1) :=
  ⟨x.1.val + (n-1-x.2.val), by omega⟩
def plus (x : Square n) : Fin (2*n-1) :=
  ⟨x.1.val + x.2.val, by omega⟩

def labels (x : Square n) : Finset (Label n) :=
  {Sum.inl (.inl x.1), Sum.inl (.inr x.2), Sum.inr (.inl (diff x)), Sum.inr (.inr (plus x))}

def support (T : Finset (Square n)) := T.image labels

@[simp] theorem labelCard (x : Square n) : (labels x).card = 4 := by
  simp [labels]

lemma diff_eq_iff (x y : Square n) :
    diff x = diff y ↔
    (x.1.val : ℤ)-x.2.val = (y.1.val : ℤ)-y.2.val := by
  rw [Fin.ext_iff]
  unfold diff
  simp only
  omega

lemma plus_eq_iff (x y : Square n) :
    plus x = plus y ↔
    (x.1.val : ℤ)+x.2.val = (y.1.val : ℤ)+y.2.val := by
  rw [Fin.ext_iff]
  unfold plus
  simp only
  omega

theorem labelsInjective : Function.Injective (labels (n:=n)) := by
  intro x y heq
  have hr : Sum.inl (Sum.inl x.1) ∈ labels y := by rw [←heq]; simp [labels]
  have hc : Sum.inl (Sum.inr x.2) ∈ labels y := by rw [←heq]; simp [labels]
  simp [labels] at hr hc
  exact Prod.ext hr hc

@[simp] theorem supportCard (T : Finset (Square n)) :
    (support T).card = T.card := card_image_of_injective _ labelsInjective

theorem intersection {x y : Square n} (hne : x ≠ y) :
    (labels x ∩ labels y).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  rw [mem_inter] at ha hb
  rcases a with (a|a)|(a|a) <;> rcases b with (b|b)|(b|b) <;>
    simp [labels] at ha hb ⊢
  all_goals
    first
    | exact ha.1.trans hb.1.symm
    | exfalso
      apply hne
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [Fin.ext_iff, diff, plus] at ha hb <;> omega

theorem disjoint_iff {x y : Square n} :
    Disjoint (labels x) (labels y) ↔
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ diff x ≠ diff y ∧ plus x ≠ plus y := by
  simp [labels,eq_comm]

/-- Exactly the ordinary-board diagonal predicate in the A000170 statement.
    The equivalence holds for every permutation, including at the empty size. -/
theorem permutationTest (σ : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i ≠ j → Disjoint (labels (i,σ i)) (labels (j,σ j))) ↔
    (∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠
       |((i : ℕ) : ℤ) - (j : ℕ)|) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  have he : σ i ≠ σ j := fun hj => h (σ.injective hj)
  rw [disjoint_iff,and_iff_right h,and_iff_right he]
  simp only [ne_eq,diff_eq_iff,plus_eq_iff,abs_eq_abs]
  omega

theorem linear (T : Finset (Square n)) : LinearBoard (support T) := by
  constructor
  · intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact labelCard x
  · intro b hb e he hne
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    exact intersection (fun h => hne (congrArg labels h))

/-- The survivor support by the four ordinary geometric exclusions. -/
def remove (T : Finset (Square n)) (x : Square n) : Finset (Square n) :=
  T.filter fun y => y.1 ≠ x.1 ∧ y.2 ≠ x.2 ∧ diff y ≠ diff x ∧ plus y ≠ plus x

theorem delete (T : Finset (Square n)) (x : Square n) :
    kept (support T) (labels x) = support (remove T x) := by
  ext b
  simp only [kept,support,remove,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨y,⟨hy,disjoint_iff.mp hd⟩,rfl⟩
  · rintro ⟨y,⟨hy,hd⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,disjoint_iff.mpr hd⟩

end Queens

variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {ρ : ℝ}

/-- Inject the deleted cells through a surviving label into the pivot's
    four labels. If two cells shared both, linearity forces equality. -/
theorem incident_card (lin : LinearBoard S) (he : e ∈ S) (i : ι) (hi : i ∉ e) :
    (star (lost S e) i).card ≤ 4 := by
  classical
  have pick (b : Finset ι) (h : b ∈ star (lost S e) i) : ∃ j, j ∈ b ∧ j ∈ e := by
    exact not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp h).1).2
  let f : ↥(star (lost S e) i) → ↥e :=
    fun b => ⟨(pick b b.property).choose,(pick b b.property).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro b a eq
    apply Subtype.ext
    have hb := mem_filter.mp b.property
    have ha := mem_filter.mp a.property
    have jb : (f b).val ∈ b.val := (pick b b.property).choose_spec.1
    have ja : (f b).val ∈ a.val := by rw [eq]; exact (pick a a.property).choose_spec.1
    by_contra hne
    have cd := lin.2 _ (mem_filter.mp hb.1).1 _ (mem_filter.mp ha.1).1 hne
    have hii := card_le_one.mp cd i (mem_inter.mpr ⟨hb.2,ha.2⟩)
       (f b).val (mem_inter.mpr ⟨jb,ja⟩)
    exact hi (hii.symm ▸ (f b).property)
  exact (card_le_card_of_injective inj).trans_eq (lin.1 e he)

theorem lost_load (lin : LinearBoard S) (he : e ∈ S) (hρ : 0 ≤ ρ)
    (cap : ∀ b ∈ S, p b ≤ ρ) (i : ι) (hi : i ∉ e) :
    load (lost S e) p i ≤ 4*ρ := by
  unfold load
  have h := sum_le_card_nsmul (star (lost S e) i) p ρ
    (fun b hb => cap b (mem_filter.mp (mem_filter.mp hb).1).1)
  rw [nsmul_eq_mul] at h
  have h' : ((star (lost S e) i).card : ℝ) ≤ 4 := by
    exact_mod_cast incident_card lin he i hi
  exact h.trans (mul_le_mul_of_nonneg_right h' hρ)

theorem lost_total (_he : e ∈ S) (hc : e.card=4) (hp : ∀ b ∈ S, 0 ≤ p b)
    (hd : ∀ i, load S p i ≤ 1) : ∑ b ∈ lost S e, p b ≤ 4 := by
  calc
    _ ≤ ∑ b ∈ lost S e, ∑ i ∈ e, (if i ∈ b then p b else 0) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb',hn⟩ := mem_filter.mp hb
      obtain ⟨j,hj,hje⟩ := not_disjoint_iff.mp hn
      have h := single_le_sum (f:=fun i => if i ∈ b then p b else 0)
        (fun i _ => ite_nonneg (hp b hb') le_rfl) hje
      rw [if_pos hj] at h
      exact h
    _ ≤ ∑ i ∈ e, load S p i := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      unfold load star
      rw [sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => ite_nonneg (hp b hb) le_rfl)
    _ ≤ ∑ _i ∈ e, (1:ℝ) := sum_le_sum (fun i _ => hd i)
    _ = 4 := by simp [hc]

end QD
end PartGeometry

-- Contraction.lean
section PartContraction
namespace QD

/-- Two tangent inequalities sandwich the difference between the two
    exponential remainders. No derivative estimate is required. -/
private theorem expDiffUp {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hR : R ≤ 1) (hle : v ≤ u) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 2 * R * |u-v| := by
  have lo := Real.add_one_le_exp (u - v)
  have hi := Real.add_one_le_exp (v - u)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at lo hi
  have eu := (abs_le.mp (Real.abs_exp_sub_one_le (hu.trans hR))).2
  have ev := (abs_le.mp (Real.abs_exp_sub_one_le (hv.trans hR))).1
  have bu : Real.exp u - 1 ≤ 2 * R := by linarith
  have bv : -(2 * R) ≤ Real.exp v - 1 := by linarith
  have hd := sub_nonneg.mpr hle
  rw [abs_of_nonneg hd]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right bv hd]
  · linarith [mul_le_mul_of_nonneg_right bu hd]

theorem expDiffSharp {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (hR : R ≤ 1) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 2 * R * |u-v| := by
  rcases le_total v u with h|h
  · exact expDiffUp hu hv hR h
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact expDiffUp hv hu hR h

theorem expDiff {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (hR : R ≤ 1/4) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 4 * R * |u-v| := by
  have h := (abs_nonneg u).trans hu
  refine (expDiffSharp hu hv (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem expQuad {u R : ℝ} (hu : |u| ≤ R) (hR : R ≤ 1/4) :
    |Real.exp u - 1 - u| ≤ R^2 := by
  refine (Real.abs_exp_sub_one_sub_id_le (hu.trans (by linarith))).trans ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hu 2

/-- The box is an ordinary closed ball for the sup metric on a finite product.
    The finite index type may be empty, and the radius may be zero. -/
theorem boxFixedPoint {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ι → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (start : ∀ i, |F 0 i| ≤ r/2)
    (lip : ∀ x y : ι → ℝ, (∀ i, |x i| ≤ r) → (∀ i, |y i| ≤ r) →
      ∀ d : ℝ, 0 ≤ d → (∀ i, |x i - y i| ≤ d) → ∀ i, |F x i - F y i| ≤ d/2) :
    ∃ x, F x = x ∧ ∀ i, |x i| ≤ r := by
  let S := Metric.closedBall (0 : ι → ℝ) r
  have box (x : ι → ℝ) : x ∈ S ↔ ∀ i, |x i| ≤ r := by
    simp only [S, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, Pi.zero_apply, sub_zero]
  have z : (0 : ι → ℝ) ∈ S := Metric.mem_closedBall_self hr
  have maps : Set.MapsTo F S S := by
    intro x hx
    apply (box _).mpr
    intro i
    have h := lip x 0 ((box _).mp hx) ((box _).mp z) r hr
      (by simpa using (box _).mp hx) i
    have h' := (abs_le.mp (start i))
    have h'' := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let K : NNReal := ⟨1/2, by norm_num⟩
  have hc : ContractingWith K (maps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    intro x y
    change dist (F x) (F y) ≤ ((1:ℝ)/2) * dist (x : ι → ℝ) (y : ι → ℝ)
    rw [one_div, inv_mul_eq_div]
    refine (dist_pi_le_iff (by positivity)).mpr ?_
    intro i
    rw [Real.dist_eq]
    exact lip x y ((box _).mp x.property) ((box _).mp y.property)
      _ dist_nonneg (fun b => by simpa [Real.dist_eq] using dist_le_pi_dist (x : ι → ℝ) (y : ι → ℝ) b) i
  have complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, hx, hfx, _⟩ := ContractingWith.exists_fixedPoint' complete maps hc z (edist_ne_top _ _)
  exact ⟨x, hfx, (box _).mp hx⟩

end QD
end PartContraction

-- Force.lean
section PartForce
/-! An exact Newton equation on the full parent label set. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ r : ℝ}

theorem split_star (S : Board ι) (e : Finset ι) (i : ι) (f : Finset ι → ℝ) :
    (∑ b ∈ star (kept S e) i, f b) + (∑ b ∈ star (lost S e) i, f b) =
      ∑ b ∈ star S i, f b := by
  have hh : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
    ext; simp [star,kept, and_left_comm, and_comm]
  have hl : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
    ext; simp [star,lost, and_left_comm, and_comm]
  rw [hh,hl,sum_filter_add_sum_filter_not]

theorem rhs_start (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι) :
    rhs S p s e 0 = source S p e := by
  ext i
  simp [rhs,source,along,remExp]

theorem chi_along (b e : Finset ι) : along (chi e) b = ((b ∩ e).card : ℝ) := by
  unfold along chi
  rw [← sum_filter]
  have u : b.filter (fun i => i ∈ e) = b ∩ e := by ext; simp
  simp [u]

lemma meet_one (lin : LinearBoard S) (he : e ∈ S) {b : Finset ι}
    (hb : b ∈ S) (hne : b ≠ e) (h : ¬ Disjoint b e) : (b ∩ e).card = 1 := by
  have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  exact le_antisymm (lin.2 b hb e he hne) pos

/-- On deleted coordinates the source really is 3p_e. On the other
coordinates it counts each lost incident cell exactly once. -/
theorem source_action (lin : LinearBoard S) (bal : balance S p s) (he : e ∈ S) (i : ι) :
    source S p e i = action S p s (chi e) i - chi e i := by
  unfold action source
  simp_rw [chi_along]
  by_cases hi : i ∈ e
  · have hsum : ∑ b ∈ star S i, p b * ((b ∩ e).card : ℝ) =
        load S p i + 3*p e := by
      have hei : e ∈ star S i := mem_filter.mpr ⟨he,hi⟩
      calc
        _ = ∑ b ∈ star S i, (p b + if e = b then 3*p e else 0) := by
          refine sum_congr rfl fun b hb => ?_
          rcases eq_or_ne b e with rfl | ne
          · simp [lin.1 _ he]; ring
          · have hd : ¬ Disjoint b e := not_disjoint_iff.mpr ⟨i,(mem_filter.mp hb).2,hi⟩
            rw [meet_one lin he (mem_filter.mp hb).1 ne hd, if_neg ne.symm]
            simp
        _ = _ := by simp [sum_add_distrib, load, hei]
    rw [hsum, if_pos hi, chi, if_pos hi]
    linarith [bal i]
  · have ha : ∑ b ∈ star S i, p b * ((b ∩ e).card : ℝ) = load (lost S e) p i := by
      rw [← split_star S e i]
      have hzero : (∑ b ∈ star (kept S e) i, p b * ((b ∩ e).card : ℝ)) = 0 := by
        apply sum_eq_zero
        intro b hb
        have hd : Disjoint b e := (mem_filter.mp (mem_filter.mp hb).1).2
        simp [disjoint_iff_inter_eq_empty.mp hd]
      rw [hzero,zero_add]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨hb1,hib⟩ := mem_filter.mp hb
      obtain ⟨hb2,hnd⟩ := mem_filter.mp hb1
      have hne : b ≠ e := by rintro rfl; contradiction
      rw [meet_one lin he hb2 hne hnd]
      simp
    rw [ha, if_neg hi, chi, if_neg hi]
    ring

omit [DecidableEq ι] in
lemma bound_along {x : ι → ℝ} {b : Finset ι} (hb : b.card = 4)
    (hx : ∀ i, |x i| ≤ r) : |along x b| ≤ 4*r := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [hb] using sum_le_card_nsmul b (fun i => |x i|) r (fun i _ => hx i)

omit [DecidableEq ι] in
lemma bound_block {A : Board ι} {f : Finset ι → ℝ} {L : ℝ}
    (hp : ∀ b ∈ A, 0 ≤ p b) (hf : ∀ b ∈ A, |f b| ≤ L) :
    |∑ b ∈ A, p b * f b| ≤ (∑ b ∈ A, p b)*L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  rw [abs_mul, abs_of_nonneg (hp b hb)]
  exact mul_le_mul_of_nonneg_left (hf b hb) (hp b hb)

lemma Parent.load_bounds (A : Parent S p s g m ρ) (i : ι) :
    0 ≤ load S p i ∧ load S p i ≤ 1 := by
  exact ⟨sum_nonneg fun b hb => (A.weights b (mem_filter.mp hb).1).1,
    by linarith [A.bal i, A.slack i]⟩

lemma Parent.force (A : Parent S p s g m ρ) (he : e ∈ S) (i : ι) :
    |source S p e i| ≤ 4*ρ := by
  have h := A.weights e he
  unfold source
  split
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i hi
    have hz : 0 ≤ load (lost S e) p i :=
      sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1
    rw [abs_of_nonneg hz]
    exact lost_load A.lin he (h.1.trans h.2) (fun b hb => (A.weights b hb).2) i hi

lemma Parent.rhs_lip (A : Parent S p s g m ρ) (he : e ∈ S)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) {x y : ι → ℝ}
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (hdiff : ∀ i, |x i - y i| ≤ d) (i : ι) :
    |rhs S p s e x i - rhs S p s e y i| ≤ (16*ρ + 32*r)*d := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  by_cases hi : i ∈ e
  · simp only [rhs,if_pos hi,sub_self,abs_zero]
    positivity
  have hL : load (lost S e) p i ≤ 4*ρ :=
    lost_load A.lin he hρ (fun b hb => (A.weights b hb).2) i hi
  have h0 : 0 ≤ load (lost S e) p i :=
    sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1
  have hsum : s i + load (kept S e) p i ≤ 1 := by
    have hs : load (kept S e) p i + load (lost S e) p i = load S p i :=
      split_star S e i p
    linarith [A.bal i]
  have hsub {b : Finset ι} (hb : b ∈ S) : |along x b - along y b| ≤ 4*d := by
    simpa only [along,sum_sub_distrib] using
      bound_along (x:=fun j => x j - y j) (A.lin.1 b hb) hdiff
  have hlost : |∑ b ∈ star (lost S e) i, p b * (along x b - along y b)| ≤
      load (lost S e) p i * (4*d) :=
    bound_block (fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1)
      (fun b hb => hsub (mem_filter.mp (mem_filter.mp hb).1).1)
  have hkeep : |∑ b ∈ star (kept S e) i, p b *
      (remExp (along x b) - remExp (along y b))| ≤ load (kept S e) p i * (32*r*d) := by
    refine bound_block (fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1) ?_
    intro b hb
    have h := (mem_filter.mp (mem_filter.mp hb).1).1
    have h4 := A.lin.1 _ h
    apply (expDiffSharp (bound_along h4 hx) (bound_along h4 hy) (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_left (hsub h) hr]
  have hs : |s i * (remExp (x i)-remExp (y i))| ≤ s i * (32*r*d) := by
    rw [abs_mul,abs_of_nonneg (A.slack i)]
    apply mul_le_mul_of_nonneg_left _ (A.slack i)
    apply (expDiffSharp (hx i) (hy i) (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_left (hdiff i) hr, mul_nonneg hr hd]
  rw [abs_le] at hlost hkeep hs ⊢
  simp only [mul_sub,sum_sub_distrib] at hlost hkeep hs
  simp only [rhs,if_neg hi]
  have ha := mul_le_mul_of_nonneg_right hsum (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hr) hd)
  have hb := mul_le_mul_of_nonneg_right hL hd
  constructor <;> linarith only [hs,hlost,hkeep,ha,hb]
end QD
end
end PartForce

-- Projection.lean
section PartProjection
/-! Projection is done after the fixed point. Deleted coordinates stay in
the ambient type, with slack one, no incidence and zero gauge in the child. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ : ℝ}

def trim (g : ι → ℝ) (e : Finset ι) (i : ι) := if i ∈ e then 0 else g i
def nextSlack (s : ι → ℝ) (e : Finset ι) (x : ι → ℝ) (i : ι) :=
  if i ∈ e then 1 else s i * exp (x i)

theorem trimmed_along (g : ι → ℝ) {b : Finset ι} (hb : b ∈ kept S e) :
    along (trim g e) b = along g b := by
  refine sum_congr rfl fun i hi => ?_
  exact if_neg (disjoint_left.mp (mem_filter.mp hb).2 hi)

variable [Fintype ι]
lemma dot_load (S : Board ι) (p : Finset ι → ℝ) (g : ι → ℝ) :
    ∑ i, g i * load S p i = ∑ b ∈ S, p b * along g b := by
  simp only [load,star,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [along, mul_comm, Finset.mul_sum]

theorem trim_sum (g : ι → ℝ) (e : Finset ι) :
    ∑ i, trim g e i = ∑ i, g i - along g e := by
  have hh (i : ι) : trim g e i = g i - if i ∈ e then g i else 0 := by
    by_cases hi : i ∈ e <;> simp [trim,hi]
  simp only [hh,sum_sub_distrib,← sum_filter,along]
  simp

lemma Parent.gauge_sum (A : Parent S p s g m ρ) : ∑ i, g i = 0 := by
  have h (i : ι) : g i = g i * load S p i := by
    linarith only [A.gauge i,congrArg (fun z : ℝ => z * g i) (A.bal i)]
  rw [sum_congr rfl (fun i _ => h i),dot_load]
  exact sum_eq_zero fun b hb => by rw [A.axes b hb,mul_zero]

lemma Parent.extended (A : Parent S p s g m ρ)
    (fixeq : shifted S p s g m h = rhs S p s e h) (i : ι) :
    nextSlack s e h i + load (kept S e) (update p h) i +
      trim g e i * ((∑ j, g j * h j)/(2*m)) = 1 := by
  by_cases hi : i ∈ e
  · have hs : star (kept S e) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      exact disjoint_left.mp (mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp hb).2 hi
    simp [nextSlack,hi,load,hs,trim]
  · have hf := congrFun fixeq i
    simp only [shifted,action,rhs,if_neg hi,remExp,mul_sub,mul_one,sum_sub_distrib] at hf
    have H := A.bal i
    unfold load at H
    rw [← split_star S e i] at H
    rw [← split_star S e i (fun b => p b * along h b)] at hf
    simp only [nextSlack,trim,if_neg hi,load,update]
    unfold load at hf
    linarith only [hf,H]

theorem Parent.balanced_child (A : Parent S p s g m ρ) (he : e ∈ S)
    (hm : 0 < m) (live : ∃ i, i ∉ e ∧ g i ≠ 0) (fixeq : shifted S p s g m h = rhs S p s e h) :
    balance (kept S e) (update p h) (nextSlack s e h) ∧ ∑ j, g j * h j = 0 := by
  let t := (∑ j, g j * h j)/(2*m)
  have hc : ∑ i, trim g e i * load (kept S e) (update p h) i = 0 := by
    rw [dot_load]
    exact sum_eq_zero fun b hb => by
      rw [trimmed_along g hb, A.axes b (mem_filter.mp hb).1,mul_zero]
  have hs : ∑ i, trim g e i = 0 := by rw [trim_sum,A.gauge_sum,A.axes e he,sub_zero]
  have ht (i : ι) : trim g e i * load (kept S e) (update p h) i +
      (trim g e i)^2 * t = trim g e i := by
    have hq : trim g e i * nextSlack s e h i = 0 := by
      by_cases hi : i ∈ e
      · simp [trim,hi]
      · simp only [trim,nextSlack, if_neg hi]
        rw [← mul_assoc, mul_comm (g i), A.gauge i, zero_mul]
    have hl := congrArg (fun z : ℝ => trim g e i * z) (A.extended fixeq i)
    dsimp [t]
    linarith only [hl,hq]
  have ht' := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => ht i)
  rw [sum_add_distrib,← sum_mul,hc,hs,zero_add] at ht'
  obtain ⟨i,hi,hg⟩ := live
  have hpos : 0 < ∑ j, (trim g e j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (by simp [trim,hi,hg])⟩
  have ht0 : t = 0 := (mul_eq_zero.mp ht').resolve_left hpos.ne'
  have hg0 := (div_eq_zero_iff.mp ht0).resolve_right (mul_ne_zero (by norm_num) hm.ne')
  exact ⟨fun i => by simpa [hg0] using A.extended fixeq i, hg0⟩
end QD
end
end PartProjection

-- Hessian.lean
section PartHessian
/-! The shifted parent operator is a linear map. Its departure from identity
has uniformly small entries and bounded row sums. The total estimate counts
incidences, so it remains valid with arbitrarily many unused labels. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ}

def shiftMap (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shifted S p s g m
  map_add' x y := by
    funext i
    simp only [shifted,action,along,Pi.add_apply,mul_add,sum_add_distrib,add_div]
    ring
  map_smul' c x := by
    funext i
    have H (b : Finset ι) : along (c • x) b = c * along x b := by
      simp only [along,Pi.smul_apply,smul_eq_mul,mul_sum]
    have J : (∑ j, g j * (c • x) j) = c * ∑ j, g j * x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have U : (∑ b ∈ star S i, p b * along (c • x) b) =
        c * ∑ b ∈ star S i, p b * along x b := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [H]
      ring
    change shifted S p s g m (c • x) i = c * shifted S p s g m x i
    unfold shifted action
    rw [J,U,Pi.smul_apply,smul_eq_mul]
    ring

@[simp] theorem shiftMap_apply (x : ι → ℝ) :
    shiftMap S p s g m x = shifted S p s g m x := rfl

def neighbour (S : Board ι) (p : Finset ι → ℝ) (i j : ι) :=
  ∑ b ∈ star S i, if j ∈ b.erase i then p b else 0

def offMatrix (S : Board ι) (p : Finset ι → ℝ) (g : ι → ℝ) (m : ℝ) (i j : ι) :=
  neighbour S p i j + g i * g j / (2*m)

lemma neighbourEval (S : Board ι) (p : Finset ι → ℝ) (i : ι) (x : ι → ℝ) :
    (∑ j, neighbour S p i j * x j) =
       ∑ b ∈ star S i, p b * ∑ j ∈ b.erase i, x j := by
  simp only [neighbour,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]

lemma offForm (A : Parent S p s g m ρ) (x : ι → ℝ) (i : ι) :
    shiftMap S p s g m x i = x i + ∑ j, offMatrix S p g m i j * x j := by
  have K : (∑ j, g i * g j / (2*m) * x j) = g i * ((∑ j, g j * x j)/(2*m)) := by
    simp only [div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have E : (∑ b ∈ star S i, p b * along x b) =
      load S p i * x i + ∑ b ∈ star S i, p b * ∑ j ∈ b.erase i, x j := by
    rw [load,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [along,←add_sum_erase b x (mem_filter.mp hb).2,mul_add]
  rw [shiftMap_apply,shifted,action,E]
  simp only [offMatrix,add_mul,sum_add_distrib]
  rw [neighbourEval,K]
  linarith only [congrArg (fun r : ℝ => r*x i) (A.bal i)]

omit [Fintype ι] in
lemma neighbourCap (A : Parent S p s g m ρ) (hρ : 0 ≤ ρ) (i j : ι) :
    0 ≤ neighbour S p i j ∧ neighbour S p i j ≤ ρ := by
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
    exact ub.1 (card_le_one.mp (A.lin.2 b sb.1 e se.1 hne)
      j (mem_inter.mpr ⟨ub.2,ue.2⟩) i (mem_inter.mpr ⟨sb.2,se.2⟩))
  have sub : U ⊆ S := fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1
  unfold neighbour
  rw [←sum_filter]
  constructor
  · exact sum_nonneg (fun b hb => (A.weights b (sub hb)).1)
  · have h := sum_le_card_nsmul U p ρ (fun b hb => (A.weights b (sub hb)).2)
    rw [nsmul_eq_mul] at h
    have hs : (U.card : ℝ) ≤ 1 := by exact_mod_cast size
    exact h.trans ((mul_le_mul_of_nonneg_right hs hρ).trans_eq (one_mul _))

lemma neighbourRow (A : Parent S p s g m ρ) (i : ι) :
    (∑ j, neighbour S p i j) = 3*load S p i := by
  have h := neighbourEval S p i (fun _ => 1)
  simp only [mul_one] at h
  rw [h,load,mul_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hs,hi⟩ := mem_filter.mp hb
  simp [card_erase_of_mem hi,A.lin.1 b hs,mul_comm]

lemma allLoads (A : Parent S p s g m ρ) :
    (∑ i, load S p i) = 4*m := by
  simp only [load,star,sum_filter]
  rw [sum_comm,←A.total,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sum_ite_mem,univ_inter,sum_const,A.lin.1 b hb]
  simp [nsmul_eq_mul]

/-- Entrywise and aggregate bounds for the actual shifted parent operator.
    In fact the sum over all entries is at most 14*m. -/
theorem offBounds (A : Parent S p s g m ρ)
    (hm : 0 < m) (hmρ : 1/(2*m) ≤ ρ)
    (hg : ∑ i, |g i| = 2*m) (hg' : ∀ i, |g i| ≤ 1) :
    (∀ x i, shiftMap S p s g m x i =
        x i + ∑ j, offMatrix S p g m i j * x j) ∧
    (∀ i j, |offMatrix S p g m i j| ≤ 2*ρ) ∧
    (∀ i, ∑ j, |offMatrix S p g m i j| ≤ 4) ∧
    (∑ i, ∑ j, |offMatrix S p g m i j|) ≤ 16*m := by
  have hm2 : 0 < 2*m := by positivity
  have hρ : 0 ≤ ρ := le_trans (by positivity) hmρ
  have H (i j : ι) : |offMatrix S p g m i j| ≤
      neighbour S p i j + |g i| * |g j| / (2*m) := by
    unfold offMatrix
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_div,abs_mul,abs_of_pos hm2,abs_of_nonneg (neighbourCap A hρ i j).1]
  have R (i : ι) : ∑ j, |offMatrix S p g m i j| ≤ 3*load S p i + |g i| := by
    have H' := sum_le_sum (s:=univ) (fun j _ => H i j)
    rw [sum_add_distrib,neighbourRow A] at H'
    simp only [div_eq_mul_inv,←sum_mul,←mul_sum,hg] at H'
    have h : |g i| * (2*m)*(2*m)⁻¹ = |g i| := by field_simp
    rw [h] at H'
    exact H'
  refine ⟨offForm A,?_,?_,?_⟩
  · intro i j
    have cap : |g i| * |g j| ≤ 1 :=
      (mul_le_mul (hg' i) (hg' j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h := (div_le_div_of_nonneg_right cap hm2.le).trans hmρ
    linarith only [H i j,h,(neighbourCap A hρ i j).2]
  · intro i
    linarith only [R i,A.bal i,A.slack i,hg' i]
  · have Z := sum_le_sum (s:=univ) (fun i _ => R i)
    rw [sum_add_distrib,←mul_sum,allLoads A,hg] at Z
    linarith only [Z,hm]

end QD
end
end PartHessian

-- Gap.lean
section PartGap
/-! An explicit inverse bound from a quadratic gap for D = I+B.
    The number of coordinates need not be controlled by the board size.
    The total and row bounds refer to B alone, including its diagonal. -/

namespace QD
open Finset
variable {ι : Type} [Fintype ι]

theorem gapSquare (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (γ : ℝ)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i) (hγ : 0 < γ) (y : ι → ℝ) :
    γ^2 * (∑ i, (y i)^2) ≤ ∑ i, (D y i)^2 := by
  have hn : 0 ≤ ∑ i, (y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with he|hp
  · rw [← he, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (γ * ∑ i, (y i)^2)^2 := by ring
    _ ≤ (∑ i, y i * D y i)^2 := pow_le_pow_left₀ (mul_nonneg hγ.le hn) (gap y) 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ y (D y)

private theorem rowBound (B : ι → ι → ℝ) (v : ι → ℝ) (d : ℝ)
    (hv : ∀ i, |v i| ≤ d) (i : ι) :
    |∑ j, B i j * v j| ≤ (∑ j, |B i j|) * d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem energyBound (B : ι → ι → ℝ) (v : ι → ℝ) (d m : ℝ)
    (hv : ∀ i, |v i| ≤ d)
    (row : ∀ i, ∑ j, |B i j| ≤ 4) (total : ∑ i, ∑ j, |B i j| ≤ 16*m) :
    (∑ i, (∑ j, B i j * v j)^2) ≤ 64*m*d^2 := by
  calc
    _ ≤ ∑ i, (∑ j, |B i j|) * (4*d^2) := by
      apply sum_le_sum
      intro i _
      have hr : 0 ≤ ∑ j, |B i j| := sum_nonneg fun _ _ => abs_nonneg _
      have hs := pow_le_pow_left₀ (abs_nonneg _) (rowBound B v d hv i) 2
      rw [sq_abs, mul_pow] at hs
      refine hs.trans ?_
      calc
        _ = (∑ j, |B i j|) * (∑ j, |B i j|) * d^2 := by rw [sq]
        _ ≤ (∑ j, |B i j|) * 4 * d^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (row i) hr) (sq_nonneg _)
        _ = _ := by ring
    _ = (∑ i, ∑ j, |B i j|) * (4*d^2) := (sum_mul _ _ _).symm
    _ ≤ (16*m)*(4*d^2) := mul_le_mul_of_nonneg_right total (by positivity)
    _ = _ := by ring

private theorem weightedRowSq (B : ι → ι → ℝ) (ρ : ℝ)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (hρ : 0 ≤ ρ) (i : ι) : ∑ j, (B i j)^2 ≤ 4*ρ := by
  calc
    _ ≤ ∑ j, |B i j| * ρ := by
      apply sum_le_sum
      intro j _
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (entry i j) (abs_nonneg _)
    _ = (∑ j, |B i j|) * ρ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (row i) hρ

/-- Write v = D x and y = x - v, so that D y = -B v.
    The gap controls y in quadratic mean. A final row estimate controls B y. -/
theorem coordinateBound (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ) (ρ m C γ : ℝ)
    (form : ∀ x i, D x i = x i + ∑ j, B i j * x j)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (total : ∑ i, ∑ j, |B i j| ≤ 16*m)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hC : ρ*m ≤ C)
    (x v : ι → ℝ) (d : ℝ) (hd : 0 ≤ d) (hv : ∀ i, |v i| ≤ d) (he : D x = v) (i : ι) :
    |x i| ≤ (5+(1+256*C)/γ)*d := by
  let y := x - v
  have Dy (l : ι) : D y l = -(∑ j, B l j * v j) := by
    unfold y
    rw [map_sub, he, Pi.sub_apply, form v]
    ring
  have e : γ^2 * (∑ j, (y j)^2) ≤ 64*m*d^2 := by
    refine (gapSquare D γ gap hγ y).trans ?_
    simp only [Dy, neg_sq]
    exact energyBound B v d m hv row total
  have hn : 0 ≤ C := (mul_nonneg hρ hm).trans hC
  have square : (γ * ∑ j, B i j * y j)^2 ≤ ((1+256*C)*d)^2 := by
    calc
      _ = γ^2 * (∑ j, B i j * y j)^2 := mul_pow _ _ _
      _ ≤ γ^2 * ((∑ j, (B i j)^2) * ∑ j, (y j)^2) :=
        mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ (B i) y) (sq_nonneg _)
      _ = (∑ j, (B i j)^2) * (γ^2 * ∑ j, (y j)^2) := by ring
      _ ≤ (4*ρ) * (64*m*d^2) :=
        mul_le_mul (weightedRowSq B ρ entry row hρ i) e
          (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      _ = 256*(ρ*m)*d^2 := by ring
      _ ≤ 256*C*d^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow (1+256*C)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (sq_nonneg _)
  have by' : |∑ j, B i j * y j| ≤ (1+256*C)/γ*d := by
    have hh := abs_le_of_sq_le_sq square (by positivity)
    rw [abs_mul, abs_of_pos hγ] at hh
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]
    exact hh
  have bv : |∑ j, B i j * v j| ≤ 4*d :=
    (rowBound B v d hv i).trans (mul_le_mul_of_nonneg_right (row i) hd)
  have rel : x i = v i + (-(∑ j, B i j * v j)) + (-(∑ j, B i j * y j)) := by
    have eq := Dy i
    rw [form y] at eq
    have hy : y i = x i - v i := rfl
    linarith
  rw [rel]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_neg]
  linarith [hv i]

theorem inverseBound (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ) (ρ m C γ : ℝ)
    (form : ∀ x i, D x i = x i + ∑ j, B i j * x j)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (total : ∑ i, ∑ j, |B i j| ≤ 16*m)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hC : ρ*m ≤ C) :
    ∃ V : (ι → ℝ) → ι → ℝ, (∀ y, D (V y) = y) ∧
      (∀ y z : ι → ℝ, ∀ d : ℝ, 0 ≤ d → (∀ i, |y i-z i| ≤ d) →
         ∀ i, |V y i-V z i| ≤ (5+(1+256*C)/γ)*d) ∧ V 0 = 0 := by
  have est := coordinateBound D B ρ m C γ form entry row total gap hγ hρ hm hC
  have inj : Function.Injective D := by
    intro x y he
    have hz : D (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hb := est (x-y) 0 0 le_rfl (by simp) hz
    funext i
    simpa [sub_eq_zero] using hb i
  obtain ⟨V,hV⟩ := (LinearMap.surjective_of_injective inj).hasRightInverse
  refine ⟨V, hV, ?_, inj ((hV 0).trans (map_zero D).symm)⟩
  intro y z d hd h i
  exact est (V y-V z) (y-z) d hd h (by rw [map_sub,hV y,hV z]) i

end QD
end PartGap

-- Motion.lean
section PartMotion
/-! No inverse of a child matrix is required. The same parent solver handles
the fixed point and the linear first variation. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r K C γ : ℝ}

def invConstant (C γ : ℝ) := 5+(1+256*(2*C))/γ
def errorCoeff (K : ℝ) := 8*K^2*(16+256*K)

structure Regular (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m C γ : ℝ)
    : Prop extends Parent S p s g m (C/m) where
  size : 1 < m
  cap : 1 ≤ C
  margin : 0 < γ
  axesTotal : ∑ i, |g i| = 2*m
  axesBound : ∀ i, |g i| ≤ 1
  axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2
  gap : ∀ x : ι → ℝ, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * shifted S p s g m x i

theorem Regular.hasSolver (A : Regular S p s g m C γ) :
    Nonempty (Solver S p s g m (invConstant C γ)) := by
  have hm : 0 < m := by linarith [A.size]
  have hC : 0 < C := by linarith [A.cap]
  have ht : 1/(2*m) ≤ C/m := by
    field_simp
    linarith [A.cap]
  obtain ⟨form,entry,row,total⟩ := offBounds A.toParent hm ht A.axesTotal A.axesBound
  obtain ⟨V,solve,lip,h0⟩ := inverseBound (shiftMap S p s g m) (offMatrix S p g m)
    (2*(C/m)) m (2*C) γ form entry row total A.gap A.margin (by positivity) hm.le
    (by rw [mul_assoc,div_mul_cancel₀ _ hm.ne'])
  exact ⟨⟨V,solve,lip,h0⟩⟩

theorem Regular.residualAxes (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∑ i, |trim g e i| = 2*(m-1) := by
  have ht : (fun i => |trim g e i|) = trim (fun i => |g i|) e := by
    ext i
    by_cases hi : i ∈ e <;> simp [trim,hi]
  rw [show (∑ i, |trim g e i|) = ∑ i, trim (fun j => |g j|) e i from
        sum_congr rfl fun i _ => congrFun ht i,trim_sum,A.axesTotal,A.axesCount e he]
  ring

theorem Regular.live (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∃ i, i ∉ e ∧ g i ≠ 0 := by
  by_contra! h
  have hz : ∀ i, trim g e i = 0 := by
    intro i
    by_cases hi : i ∈ e
    · simp [trim,hi]
    · simp [trim,hi,h i hi]
  have hsum := A.residualAxes he
  simp only [hz,abs_zero,sum_const_zero] at hsum
  linarith [A.size]

/-- Every solution obeying these bounds is balanced on each surviving label.
w is the full response, and h is an extension of the actual child log change. -/
structure Step (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (e : Finset ι)
    (m r D : ℝ) (h w : ι → ℝ) : Prop where
  response : shifted S p s g m w = source S p e
  equation : shifted S p s g m h = rhs S p s e h
  gauge : ∑ i, g i * h i = 0
  balanced : balance (kept S e) (update p h) (nextSlack s e h)
  small : ∀ i, |h i| ≤ r
  linear : ∀ i, |w i| ≤ r
  error : ∀ i, |h i-w i| ≤ D

theorem Parent.construct (A : Parent S p s g m ρ) (he : e ∈ S) (hm : 0 < m)
    (live : ∃ i, i ∉ e ∧ g i ≠ 0) (V : Solver S p s g m K) (hK : 0 ≤ K)
    (radius : r = 8*K*ρ) (box : r ≤ 1/8) (small : K*(16*ρ + 32*r) ≤ 1/2) :
    ∃ h, Step S p s g e m r (errorCoeff K * ρ^2) h (V.V (source S p e)) := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  have hr : 0 ≤ r := by rw [radius]; positivity
  let F : (ι → ℝ) → ι → ℝ := fun x => V.V (rhs S p s e x)
  have st (i : ι) : |V.V (source S p e) i| ≤ r/2 := by
    have H := V.lip (source S p e) 0 (4*ρ) (by positivity)
      (fun j => by simpa using A.force he j) i
    rw [V.zero, Pi.zero_apply, sub_zero] at H
    linarith only [H,radius]
  have start (i : ι) : |F 0 i| ≤ r/2 := by
    simpa [F,rhs_start] using st i
  have lip (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ r)
      (d : ℝ) (hd : 0 ≤ d) (hdiff : ∀ i, |x i-y i| ≤ d) (i : ι) :
      |F x i - F y i| ≤ d/2 := by
    refine (V.lip _ _ _ (by positivity : 0 ≤ (16*ρ+32*r)*d)
      (A.rhs_lip he hr box hx hy hd hdiff) i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right small hd]
  obtain ⟨x,hx,bx⟩ := boxFixedPoint F r hr start lip
  have eq : shifted S p s g m x = rhs S p s e x := by
    calc
      _ = shifted S p s g m (F x) := congrArg _ hx.symm
      _ = _ := V.solve _
  obtain ⟨bal,hg⟩ := A.balanced_child he hm live eq
  refine ⟨x,V.solve _,eq,hg,bal,bx,fun i => (st i).trans (by linarith),?_⟩
  intro i
  have hdiff := A.rhs_lip he hr box bx (y:=0) (fun _ => by simpa using hr) hr
    (fun j => by simpa using bx j)
  rw [rhs_start] at hdiff
  have hi := V.lip _ _ _ (by positivity : 0 ≤ (16*ρ+32*r)*r) hdiff i
  change |F x i - _| ≤ _ at hi
  rw [hx] at hi
  refine hi.trans (le_of_eq ?_)
  rw [radius]
  unfold errorCoeff
  ring

def threshold (C K : ℝ) := 2*K*(16+256*K)*C

theorem Regular.parameters (A : Regular S p s g m C γ) (large : threshold C K ≤ m)
    (hK : K = invConstant C γ) :
    0 < K ∧ 0 < C/m ∧ 8*K*(C/m) ≤ 1/8 ∧ K*(16*(C/m)+32*(8*K*(C/m))) ≤ 1/2 := by
  have hm : 0 < m := by linarith [A.size]
  have hC : 0 < C := by linarith [A.cap]
  have hg := A.margin
  have hk : 0 < K := by rw [hK]; unfold invConstant; positivity
  unfold threshold at large
  refine ⟨hk,by positivity,?_,?_⟩
  · field_simp
    have hk5 : 5 ≤ K := by rw [hK]; unfold invConstant; exact le_add_of_nonneg_right (by positivity)
    have h := mul_le_mul_of_nonneg_right hk5 (show 0 ≤ K*C by positivity)
    linarith only [large,h,show 0 ≤ K*C by positivity]
  · field_simp
    linarith only [large]

theorem Regular.step (A : Regular S p s g m C γ) (he : e ∈ S)
    (large : threshold C (invConstant C γ) ≤ m) :
    ∃ h w, Step S p s g e m (8*invConstant C γ*(C/m))
      (errorCoeff (invConstant C γ) * (C/m)^2) h w := by
  obtain ⟨V⟩ := A.hasSolver
  obtain ⟨hk,_,box,sm⟩ := A.parameters large rfl
  obtain ⟨x,hx⟩ := A.toParent.construct he (by linarith [A.size]) (A.live he)
    V hk.le rfl box sm
  exact ⟨x,_,hx⟩
end QD
end
end PartMotion

-- Movement.lean
section PartMovement
/-!
Movement and cubic sums for the deletion step, independent of the total
number of labels. All estimates use only the parent and child balances,
an upper bound on the new log increments, and the total lost mass.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r : ℝ}

private lemma small_exp_bounds {a : ℝ} (ha : |a| ≤ 1 / 2) :
    |a| ≤ 2 * |exp a - 1| ∧ |exp a - 1| ≤ 2 * |a| := by
  have ht := abs_exp_sub_one_sub_id_le (show |a| ≤ 1 by linarith)
  have he : a^2 ≤ |a|/2 := by
    have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg a)
    nlinarith [sq_abs a]
  have h₁ := abs_sub_le a (exp a - 1) 0
  have h₂ := abs_sub_le (exp a - 1) a 0
  rw [sub_zero, sub_zero, abs_sub_comm a (exp a-1)] at h₁
  rw [sub_zero, sub_zero] at h₂
  constructor <;> linarith

private lemma kept_along_bound (lin : LinearBoard S) (hmov : ∀ i ∉ e, |h i| ≤ r)
    {b : Finset ι} (hb : b ∈ kept S e) : |along h b| ≤ 4*r := by
  obtain ⟨hbS,hbe⟩ := mem_filter.mp hb
  have hsum := (abs_sum_le_sum_abs h b).trans (sum_le_card_nsmul b (fun i => |h i|) r
    (fun i hi => hmov i (disjoint_left.mp hbe hi)))
  rw [lin.1 b hbS, nsmul_eq_mul] at hsum
  simpa only [along, Nat.cast_ofNat] using hsum

private lemma move_load_error (lin : LinearBoard S)
    (hp : ∀ b ∈ S, 0 ≤ p b) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r) (i : ι) :
    |load S p i - load (kept S e) (update p h) i| ≤
      load (lost S e) p i + 8*r * load S p i := by
  have hkeep : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
    ext b
    simp [kept, star, and_left_comm, and_comm]
  have hlost : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
    ext b
    simp [lost, star, and_left_comm, and_comm]
  unfold load
  rw [hkeep, hlost, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun b hb => ?_)
  have hbS := (mem_filter.mp hb).1
  have hb0 := hp b hbS
  by_cases hbe : Disjoint b e
  · rw [if_pos hbe, if_neg (not_not.mpr hbe), zero_add]
    have hb' : b ∈ kept S e := mem_filter.mpr ⟨hbS,hbe⟩
    have hq := kept_along_bound lin hmov hb'
    have hq' := (small_exp_bounds (show |along h b| ≤ 1/2 by linarith)).2
    rw [abs_sub_comm, update, ← mul_sub_one, abs_mul, abs_of_nonneg hb0, mul_comm (8*r)]
    exact mul_le_mul_of_nonneg_left (by linarith) hb0
  · rw [if_neg hbe, if_pos hbe, sub_zero, abs_of_nonneg hb0]
    exact le_add_of_nonneg_right (by positivity)

variable [Fintype ι]

/-- Every label incidence counted once. -/
theorem movement_incidence (hcard : ∀ b ∈ S, b.card = 4) :
    ∑ i, load S p i = 4 * ∑ b ∈ S, p b := by
  unfold load star
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter]
  have he : univ.filter (fun i => i ∈ b) = b := by ext; simp
  rw [he, sum_const, hcard b hb, nsmul_eq_mul, Nat.cast_ofNat]

private lemma movement_partial {U : Board ι} {T : Finset ι}
    (hU : U ⊆ S) (A : Parent S p s g m ρ) :
    ∑ i ∈ T, load U p i ≤ 4 * ∑ b ∈ U, p b := by
  rw [← movement_incidence (fun b hb => A.lin.1 b (hU hb))]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_
  exact fun i _ _ => sum_nonneg fun b hb => (A.weights b (hU (mem_filter.mp hb).1)).1

/-- Only lost mass and the total parent mass enter the slack estimate. -/
theorem movement_slack (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), s i * |h i| ≤ 32 + 64*m*r := by
  let T := univ.filter (fun i => i ∉ e)
  have step (i : ι) (hi : i ∈ T) :
      s i * |h i| ≤ 2 * (load (lost S e) p i + 8*r * load S p i) := by
    have hi' : i ∉ e := (mem_filter.mp hi).2
    have h₁ := (small_exp_bounds (show |h i| ≤ 1/2 by linarith [hmov i hi'])).1
    have h₂ := move_load_error A.lin (fun b hb => (A.weights b hb).1) hr small hmov i
    have h₃ : load S p i - load (kept S e) (update p h) i =
        s i * (exp (h i) - 1) := by linarith only [A.bal i, child i hi']
    rw [h₃, abs_mul, abs_of_nonneg (A.slack i)] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (A.slack i)]
  apply (sum_le_sum step).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have h₁ := movement_partial (T:=T) (U:=lost S e) (filter_subset _ _) A
  have h₂ := movement_partial (T:=T) (U:=S) (le_refl _) A
  rw [A.total] at h₂
  linarith only [h₁, hlost, mul_le_mul_of_nonneg_left h₂ hr]

theorem movement_one (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*m*r := by
  let T := univ.filter (fun i => i ∉ e)
  have step (i : ι) (hi : i ∈ T) :
      |h i| ≤ s i * |h i| + r * load S p i := by
    have h₁ : 0 ≤ load S p i :=
      sum_nonneg fun b hb => (A.weights b (mem_filter.mp hb).1).1
    have h₂ := mul_le_mul_of_nonneg_right (hmov i (mem_filter.mp hi).2) h₁
    linarith only [h₂, congrArg (fun y : ℝ => y * |h i|) (A.bal i)]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib, ← mul_sum]
  have h₁ := movement_partial (T:=T) (U:=S) (le_refl _) A
  rw [A.total] at h₁
  have h₂ : ∑ i ∈ T, s i * |h i| ≤ 32 + 64*m*r :=
    movement_slack A hlost hr small hmov child
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hr]

/-- The two sums that multiply the cubic Taylor remainder bound.
The first sum uses old weights on surviving cells. -/
theorem movement_cube (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    (∑ b ∈ kept S e, p b * |along h b|^3)
      + (∑ i ∈ univ.filter (fun i => i ∉ e), s i * |h i|^3)
      ≤ r^2*(32 + 128*m*r) := by
  let T := univ.filter (fun i => i ∉ e)
  have hc : ∑ b ∈ kept S e, p b * |along h b|^3 ≤ m * (4*r)^3 := by
    have H : ∑ b ∈ kept S e, p b ≤ m := by
      rw [← A.total]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => (A.weights b hb).1)
    apply le_trans _ (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (4*r)^3))
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    have hp := (A.weights b (mem_filter.mp hb).1).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (kept_along_bound A.lin hmov hb) 3) hp
  have hs : ∑ i ∈ T, s i * |h i|^3 ≤ (32 + 64*m*r) * r^2 := by
    have H : ∑ i ∈ T, s i * |h i| ≤ 32 + 64*m*r :=
      movement_slack A hlost hr small hmov child
    apply le_trans _ (mul_le_mul_of_nonneg_right H (sq_nonneg r))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [pow_succ' _ 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hmov i (mem_filter.mp hi).2) 2)
      (mul_nonneg (A.slack i) (abs_nonneg _))
  apply (add_le_add hc hs).trans
  exact le_of_eq (by ring)

end QD
end
end PartMovement

-- Potential.lean
section PartPotential
/-!
The potential change on rebalancing, after deleting the pivot and its labels.
The trapezoidal rule uses exact balance at both endpoints. No third derivative
bound is assumed. The loss of deleted incidences appears with a minus sign.
-/

noncomputable section
namespace QD
open Finset Real

def trapRem (a : ℝ) := exp a - 1 - a * (exp a + 1) / 2

theorem trap_bound {a : ℝ} (ha : |a| ≤ 1) : |trapRem a| ≤ |a|^3 := by
  have ht := Real.exp_bound ha (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have h₂ : |a * (exp a - 1 - a) / 2| ≤ |a|^3 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul]
    have h := mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_id_le ha) (abs_nonneg a)
    rw [← sq_abs a] at h
    linarith
  have he : trapRem a =
      (exp a - (1 + a + a^2 / 2)) - a * (exp a - 1 - a) / 2 := by
    unfold trapRem
    ring
  rw [he, sub_eq_add_neg _ (_ / 2)]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith only [ht, h₂, show 0 ≤ |a|^3 by positivity]

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r : ℝ}

/-- Child potential at the adjusted logs minus the value at the inherited
logs, with the same child support and the same surviving labels. -/
def potentialDelta (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι)
    (h : ι → ℝ) :=
  (∑ b ∈ kept S e, (update p h b - p b)) +
    ∑ i ∈ univ.filter (fun i => i ∉ e), (s i * (exp (h i) - 1) - h i)

/-- The weighted sum of cell increments can be taken over the surviving labels. -/
theorem kept_pairing (S : Board ι) (e : Finset ι) (p : Finset ι → ℝ) (h : ι → ℝ) :
    ∑ b ∈ kept S e, p b * along h b =
      ∑ i ∈ univ.filter (fun i => i ∉ e), load (kept S e) p i * h i := by
  simp only [load, star, sum_filter (p := fun b => _ ∈ b), sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have he : (univ.filter (fun i => i ∉ e)).filter (fun i => i ∈ b) = b := by
    ext i
    have d := disjoint_left.mp (mem_filter.mp hb).2
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hi => d hi
  simp only [ite_mul, zero_mul, ← sum_filter, he, along, mul_sum]

theorem potential_exact (bal : balance S p s)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    potentialDelta S p s e h +
        (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i) / 2 =
      (∑ b ∈ kept S e, p b * trapRem (along h b))
        + ∑ i ∈ univ.filter (fun i => i ∉ e), s i * trapRem (h i) := by
  let T := univ.filter (fun i => i ∉ e)
  have hc : ∑ b ∈ kept S e, p b * trapRem (along h b) =
      (∑ b ∈ kept S e, (update p h b - p b)) -
        ((∑ i ∈ T, load (kept S e) (update p h) i * h i) +
         (∑ i ∈ T, load (kept S e) p i * h i)) / 2 := by
    unfold T
    rw [← kept_pairing, ← kept_pairing, ← sum_add_distrib, div_eq_mul_inv,
      sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold trapRem update
    ring
  have hs : ∑ i ∈ T, s i * trapRem (h i) =
      (∑ i ∈ T, (s i * (exp (h i) - 1) - h i)) +
        ((∑ i ∈ T, load (kept S e) (update p h) i * h i) +
         (∑ i ∈ T, load (kept S e) p i * h i) +
         (∑ i ∈ T, load (lost S e) p i * h i)) / 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, div_eq_mul_inv,
      sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hu : load (kept S e) p i + load (lost S e) p i = load S p i :=
      split_star S e i p
    have ht : s i * (exp (h i) + 1) +
        load (kept S e) (update p h) i + load (kept S e) p i + load (lost S e) p i = 2 := by
      linarith only [hu, bal i, child i (mem_filter.mp hi).2]
    unfold trapRem
    linarith only [congrArg (fun y : ℝ => y * h i) ht]
  unfold T at hc hs
  rw [hc, hs, potentialDelta]
  ring

/-- An explicit cubic estimate independent of the number of labels. -/
theorem potential_bound (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    |potentialDelta S p s e h +
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i) / 2|
      ≤ r^2*(32 + 128*m*r) := by
  rw [potential_exact A.bal child]
  apply (abs_add_le _ _).trans
  refine le_trans (add_le_add ?_ ?_) (movement_cube A hlost hr small hmov child)
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b hb
    have hb' := mem_filter.mp hb
    have h₀ := (A.weights b hb'.1).1
    have he := (abs_sum_le_sum_abs h b).trans (sum_le_card_nsmul b (fun i => |h i|) r
      (fun i hi => hmov i (disjoint_left.mp hb'.2 hi)))
    rw [A.lin.1 b hb'.1, nsmul_eq_mul, Nat.cast_ofNat] at he
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (trap_bound (by unfold along; linarith)) h₀
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (A.slack i)]
    exact mul_le_mul_of_nonneg_left
      (trap_bound (by linarith [hmov i (mem_filter.mp hi).2])) (A.slack i)

end QD
end
end PartPotential

-- Square.lean
section PartSquare
/-!
Square-mass expansion for one actual deletion (C2, §D).
Every cell has four distinct labels and any two different cells meet at most once.
The nonlinear survivor weight is p b * exp (along h b). A deleted cell has
weight zero. In the linear prediction the pivot is counted four times.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type}

private lemma four_bound {b : Finset ι} (hb : b.card = 4) {f : ι → ℝ} {a : ℝ}
    (hf : ∀ i ∈ b, |f i| ≤ a) : |2 * along f b| ≤ 8*a := by
  have h := (abs_sum_le_sum_abs f b).trans (sum_le_card_nsmul b (fun i => |f i|) a hf)
  rw [hb, nsmul_eq_mul] at h
  norm_num at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold along
  linarith

/-- Only use Taylor's inequality at labels still present in the child. -/
private lemma survivor_bound {b : Finset ι} {ρ r D p : ℝ} {h w : ι → ℝ}
    (hb : b.card = 4) (hp : 0 ≤ p ∧ p ≤ ρ) (small : 8*r ≤ 1)
    (hmov : ∀ i ∈ b, |h i| ≤ r ∧ |h i - w i| ≤ D) :
    |(p * exp (along h b))^2 - p^2 - p^2 * (2 * along w b)|
      ≤ p * ρ * (64 * r^2 + 8 * D) := by
  have hh : |2 * along h b| ≤ 8*r := four_bound hb (fun i hi => (hmov i hi).1)
  have he : |2 * along h b - 2 * along w b| ≤ 8*D := by
    have e := four_bound (f := fun i => h i - w i) hb (fun i hi => (hmov i hi).2)
    simpa only [along, sum_sub_distrib, mul_sub] using e
  have he' : (2 * along h b)^2 ≤ (8*r)^2 :=
    sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
  have ht := abs_exp_sub_one_sub_id_le (hh.trans small)
  have hb' : |exp (2 * along h b) - 1 - 2 * along w b| ≤ 64*r^2 + 8*D := by
    apply (abs_sub_le _ (2 * along h b) _).trans
    linarith only [he', ht, he]
  have hid : (p * exp (along h b))^2 - p^2 - p^2 * (2 * along w b) =
      p^2 * (exp (2 * along h b) - 1 - 2 * along w b) := by
    rw [two_mul (along h b), exp_add]
    ring
  rw [hid, abs_mul, abs_sq]
  have hpp : p^2 ≤ p * ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left hp.2 hp.1
  exact mul_le_mul hpp hb' (abs_nonneg _) (mul_nonneg hp.1 (hp.1.trans hp.2))

variable [DecidableEq ι]

/-- The extra three hits of the pivot have total square-mass cost at most 3ρ². -/
private lemma deleted_bound {S : Board ι} {b e : Finset ι} {p ρ r : ℝ} {w : ι → ℝ}
    (lin : LinearBoard S) (he : e ∈ S) (hb : b ∈ S) (hit : ¬ Disjoint b e)
    (hp : 0 ≤ p ∧ p ≤ ρ) (hw : ∀ i, |w i| ≤ r) :
    |0 - p^2 - p^2 * (2 * along w b - ((b ∩ e).card : ℝ))|
      ≤ p * ρ * (8*r) + (if b = e then 3 * ρ^2 else 0) := by
  have hq : |2 * along w b| ≤ 8*r := four_bound (lin.1 b hb) (fun i _ => hw i)
  have hpp : p^2 ≤ p * ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left hp.2 hp.1
  have herr : |-(p^2 * (2 * along w b))| ≤ p * ρ * (8*r) := by
    rw [abs_neg, abs_mul, abs_sq]
    exact mul_le_mul hpp hq (abs_nonneg _) (mul_nonneg hp.1 (hp.1.trans hp.2))
  by_cases pivot : b = e
  · subst b
    rw [if_pos rfl, inter_self, lin.1 e he]
    norm_num
    have hid : 0 - p^2 - p^2 * (2 * along w e - 4) =
        -(p^2 * (2 * along w e)) + 3 * p^2 := by ring
    have hpp' := mul_self_le_mul_self hp.1 hp.2
    have hcost : |3 * p^2| ≤ 3 * ρ^2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hcost' := (abs_add_le _ _).trans (add_le_add herr hcost)
    rw [← hid] at hcost'
    simpa using hcost'
  · have hpos : 0 < (b ∩ e).card := card_pos.mpr
      (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hit))
    have hle := lin.2 b hb e he pivot
    rw [if_neg pivot, add_zero, show (b ∩ e).card = 1 by omega, Nat.cast_one]
    rw [show 0 - p^2 - p^2 * (2 * along w b - 1) = -(p^2 * (2 * along w b)) by ring]
    exact herr

/-- The survivor error is charged against all parent mass, the loss error only
against deleted mass, and the extra self-intersections against one pivot. -/
theorem square_bound {S : Board ι} {e : Finset ι} {p : Finset ι → ℝ}
    {h w : ι → ℝ} {ρ r D m : ℝ}
    (lin : LinearBoard S) (he : e ∈ S) (hp : ∀ b ∈ S, 0 ≤ p b ∧ p b ≤ ρ)
    (norm : ∑ b ∈ S, p b = m) (loss : ∑ b ∈ lost S e, p b ≤ 4)
    (hr : 0 ≤ r) (small : 8*r ≤ 1) (hD : 0 ≤ D)
    (hmov : ∀ i ∉ e, |h i| ≤ r ∧ |h i - w i| ≤ D) (hw : ∀ i, |w i| ≤ r) :
    |(∑ b ∈ kept S e, (update p h b)^2) - (∑ b ∈ S, (p b)^2)
      - (∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ)))|
      ≤ m*ρ*(64*r^2 + 8*D) + 32*r*ρ + 3*ρ^2 := by
  let f (b : Finset ι) := (if Disjoint b e then (update p h b)^2 else 0)
    - (p b)^2 - (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))
  have hρ := (hp e he).1.trans (hp e he).2
  have bound (b : Finset ι) (hb : b ∈ S) :
      |f b| ≤ p b * ρ * (64*r^2 + 8*D)
        + (if ¬ Disjoint b e then p b * ρ * (8*r) else 0)
        + (if b = e then 3 * ρ^2 else 0) := by
    have pb := (hp b hb).1
    unfold f
    by_cases hbe : Disjoint b e
    · rw [if_pos hbe, if_neg (not_not.mpr hbe), add_zero,
        disjoint_iff_inter_eq_empty.mp hbe, card_empty, Nat.cast_zero, sub_zero]
      apply (survivor_bound (h := h) (w := w) (lin.1 b hb) (hp b hb) small
        (fun i hi => hmov i (disjoint_left.mp hbe hi))).trans
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [if_neg hbe, if_pos hbe, add_assoc]
      apply (deleted_bound lin he hb hbe (hp b hb) hw).trans
      exact le_add_of_nonneg_left (by positivity)
  have heq : ∑ b ∈ S, f b = (∑ b ∈ kept S e, (update p h b)^2) - (∑ b ∈ S, (p b)^2)
      - (∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))) := by
    unfold f kept
    rw [sum_sub_distrib, sum_sub_distrib, sum_filter]
  rw [← heq]
  apply ((abs_sum_le_sum_abs f S).trans (sum_le_sum bound)).trans
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_ite_eq', if_pos he,
    ← sum_mul, ← sum_mul, norm, ← sum_mul, ← sum_mul]
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right loss hρ) (show (0:ℝ) ≤ 8*r by positivity)
  unfold lost at hl
  linarith only [hl]

/-- The displayed error has size constant / m² when ρ=C/m, r=8Kρ
and the pointwise linearization error D is Lρ². -/
theorem square_scale (C K L m : ℝ) (hm : 0 < m) :
    m*(C/m)*(64*(8*K*(C/m))^2 + 8*(L*(C/m)^2)) +
      32*(8*K*(C/m))*(C/m) + 3*(C/m)^2 =
    ((4096*K^2 + 8*L)*C^3 + (256*K+3)*C^2) / m^2 := by
  field_simp
  ring

end QD
end
end PartSquare

-- Estimates.lean
section PartEstimates
/-! Explicit bounds on rebalancing and square mass. No count of labels
occurs in the constants. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r K C γ D : ℝ}

def workTerm (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (w : ι → ℝ) :=
  ∑ i, source S p e i * w i

/-- Only the surviving labels are interpreted as log increments. -/
theorem Step.on_survivors (H : Step S p s g e m r D h w) :
    ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1 :=
  fun i hi => by simpa [nextSlack,hi] using H.balanced i

omit [Fintype ι] in
lemma Parent.loss (A : Parent S p s g m ρ) (he : e ∈ S) :
    ∑ b ∈ lost S e, p b ≤ 4 :=
  lost_total he (A.lin.1 _ he) (fun _ hb => (A.weights _ hb).1)
    (fun i => (A.load_bounds i).2)

lemma Parent.surviving_load (A : Parent S p s g m ρ) (he : e ∈ S) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i ≤ 16 := by
  have H := movement_incidence (p:=p) (S:=lost S e)
    (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
  apply le_trans _ (show ∑ i, load (lost S e) p i ≤ 16 by linarith [A.loss he])
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  exact fun _ _ _ => sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1

lemma Step.work_error (H : Step S p s g e m r D h w)
    (A : Parent S p s g m ρ) (he : e ∈ S) (_hr : 0 ≤ r) (hd : 0 ≤ D) :
    |workTerm S p e w -
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i)| ≤
        16*D + 12*ρ*r := by
  have hρ := (A.weights _ he).1.trans (A.weights _ he).2
  have h1 : |∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * (w i - h i)| ≤
      16*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (A.surviving_load he) hd)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hl : 0 ≤ load (lost S e) p i :=
      sum_nonneg fun b hb => (A.weights _ (mem_filter.mp (mem_filter.mp hb).1).1).1
    rw [abs_mul,abs_of_nonneg hl,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (H.error i) hl
  have h2 : |∑ i ∈ e, 3*p e*w i| ≤ 12*ρ*r := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ (3*ρ*r) ?_)
    · rw [A.lin.1 _ he,nsmul_eq_mul,Nat.cast_ofNat]; linarith
    · intro i _
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (A.weights _ he).1)]
      exact mul_le_mul (by linarith [(A.weights _ he).2]) (H.linear i)
        (abs_nonneg _) (by positivity)
  have heq : workTerm S p e w = (∑ i ∈ e, 3*p e*w i) +
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * w i) := by
    unfold workTerm
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ e)]
    congr 1
    · rw [show univ.filter (fun i => i ∈ e) = e by ext; simp]
      exact sum_congr rfl fun i hi => by rw [source,if_pos hi]
    · exact sum_congr rfl fun i hi => by rw [source,if_neg (mem_filter.mp hi).2]
  rw [heq]
  simp only [mul_sub,sum_sub_distrib] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

def potError (m ρ r D : ℝ) := 2*r^2*(32+128*m*r) + 16*D + 12*ρ*r

theorem Step.cost (H : Step S p s g e m r D h w) (A : Parent S p s g m ρ)
    (he : e ∈ S) (hr : 0 ≤ r) (hs : 8*r ≤ 1) (hd : 0 ≤ D) :
    |2*potentialDelta S p s e h + workTerm S p e w| ≤ potError m ρ r D := by
  have h1 := H.work_error A he hr hd
  have h2 := potential_bound A (A.loss he) hr hs (fun i _ => H.small i) H.on_survivors
  unfold potError
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

def sqMass (S : Board ι) (p : Finset ι → ℝ) := ∑ b ∈ S, (p b)^2
def sqLead (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (w : ι → ℝ) :=
  ∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))

def sqConstant (C K : ℝ) :=
  (4096*K^2 + 8*errorCoeff K)*C^3 + (256*K+3)*C^2
def potConstant (C K : ℝ) :=
  2*(8*K*C)^2*(32+128*(8*K*C)) + 16*errorCoeff K*C^2 + 12*C*(8*K*C)

def UniformStep (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (e : Finset ι)
    (m C K : ℝ) (h w : ι → ℝ) :=
  Step S p s g e m (8*K*(C/m)) (errorCoeff K*(C/m)^2) h w

theorem uniform_errors (A : Parent S p s g m (C/m)) (he : e ∈ S)
    (hm : 0 < m) (hc : 0 < C) (hk : 0 < K) (small : 8*K*(C/m) ≤ 1/8)
    (H : UniformStep S p s g e m C K h w) :
    (∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*(8*K*C)) ∧
    |2*potentialDelta S p s e h + workTerm S p e w| ≤ potConstant C K / m^2 ∧
    |sqMass (kept S e) (update p h) - sqMass S p - sqLead S p e w| ≤ sqConstant C K / m^2 := by
  unfold UniformStep at H
  have hr : 0 ≤ 8*K*(C/m) := by positivity
  have hs : 8*(8*K*(C/m)) ≤ 1 := by linarith
  have hd : 0 ≤ errorCoeff K * (C/m)^2 := by unfold errorCoeff; positivity
  refine ⟨?_,?_,?_⟩
  · apply (movement_one A (A.loss he) hr hs (fun i _ => H.small i) H.on_survivors).trans
    apply le_of_eq
    field_simp
  · apply (H.cost A he hr hs hd).trans
    apply le_of_eq
    unfold potError potConstant
    field_simp
  · exact (square_bound A.lin he A.weights A.total (A.loss he) hr hs hd
      (fun i _ => ⟨H.small i,H.error i⟩) H.linear).trans
        (le_of_eq (square_scale C K (errorCoeff K) m hm))

end QD
end
end PartEstimates

-- Response.lean
section PartResponse
/-! Exact centering for a family of actual linear responses. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r K C γ : ℝ}

theorem Parent.chi_shift (A : Parent S p s g m ρ) (he : e ∈ S) :
    shiftMap S p s g m (chi e) = source S p e + chi e := by
  have dot : ∑ i, g i * chi e i = 0 := by
    simpa [chi, mul_ite,along] using (show along g e = 0 from A.axes e he)
  ext i
  simp only [shiftMap_apply, shifted, dot,zero_div,mul_zero,add_zero,Pi.add_apply]
  linarith only [source_action A.lin A.bal he i]

theorem Regular.injective (A : Regular S p s g m C γ) :
    Function.Injective (shiftMap S p s g m) := by
  intro x y he
  have hz : shiftMap S p s g m (x-y) = 0 := by rw [map_sub,he,sub_self]
  have h := A.gap (x-y)
  change γ * _ ≤ ∑ i, (x-y) i * shiftMap S p s g m (x-y) i at h
  simp only [hz, Pi.zero_apply,mul_zero,sum_const_zero] at h
  have hu : ∑ i, ((x-y) i)^2 ≤ 0 := nonpos_of_mul_nonpos_right h A.margin
  ext i
  have hi := single_le_sum (f:=fun i => ((x-y) i)^2) (fun i _ => sq_nonneg _) (mem_univ i)
  simp only [Pi.sub_apply] at hi hu
  nlinarith only [hi,hu]

def axisHalf (g : ι → ℝ) (i : ι) := |g i|/2

theorem Regular.unit (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) :
    shiftMap S p s g m (axisHalf g) = load S p := by
  have ge (i : ι) : g i * axisHalf g i = g i / 2 := by
    rcases sgn i with h | h <;> simp [axisHalf,h,div_eq_mul_inv]
  have gn : ∑ i, g i * axisHalf g i = 0 := by
    simp_rw [ge]
    simp only [div_eq_mul_inv,←sum_mul]
    rw [A.toParent.gauge_sum,zero_mul]
  have H (b : Finset ι) (hb : b ∈ S) : along (axisHalf g) b = 1 := by
    unfold along axisHalf
    simp only [div_eq_mul_inv,←sum_mul]
    rw [show (∑ i ∈ b, |g i|) = 2 from A.axesCount _ hb]
    norm_num
  ext i
  have zg : s i * axisHalf g i = 0 := by
    rcases mul_eq_zero.mp (A.gauge i) with h | h <;> simp [axisHalf,h]
  simp only [shiftMap_apply,shifted,action,zg,gn,zero_div,mul_zero,add_zero,zero_add]
  exact sum_congr rfl fun b hb => by rw [H _ (mem_filter.mp hb).1,mul_one]

/-- Every solution of the shifted parent equation for source(e) gives the
same contraction. The proof does not assume a cancellation identity. -/
theorem Regular.response_sum (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e) :
    ∑ e ∈ S, p e • (chi e - W e) = axisHalf g := by
  apply A.injective
  rw [map_sum,A.unit sgn]
  have h (e : Finset ι) (he : e ∈ S) :
      shiftMap S p s g m (p e • (chi e - W e)) = p e • chi e := by
    have hr : shiftMap S p s g m (W e) = source S p e := resp e he
    rw [map_smul,map_sub,A.toParent.chi_shift he,hr,add_sub_cancel_left]
  rw [sum_congr rfl h]
  ext i
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chi,mul_ite,load,star,sum_filter]

def responseCoeff (W : Finset ι → ι → ℝ) (b e : Finset ι) :=
  ((b ∩ e).card : ℝ) - along (W e) b

theorem Regular.response_one (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e)
    (b : Finset ι) (hb : b ∈ S) :
    ∑ e ∈ S, p e * responseCoeff W b e = 1 := by
  have h := congrArg (fun x => along x b) (A.response_sum sgn W resp)
  have he (e : Finset ι) : responseCoeff W b e = along (chi e - W e) b := by
    rw [responseCoeff,← chi_along]
    simp only [along,Pi.sub_apply,sum_sub_distrib]
  simp only [along,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [sum_comm] at h
  simp only [he,along,mul_sum]
  rw [h]
  unfold axisHalf
  simp only [div_eq_mul_inv,←sum_mul]
  rw [show (∑ i ∈ b, |g i|) = 2 from A.axesCount _ hb]
  norm_num

def centeredTerm (S : Board ι) (p B : Finset ι → ℝ)
    (W : Finset ι → ι → ℝ) (e : Finset ι) :=
  (∑ b ∈ S, p b * B b * responseCoeff W b e) - B e

theorem Regular.centered (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e) (B : Finset ι → ℝ) :
    ∑ e ∈ S, p e * centeredTerm S p B W e = 0 := by
  simp only [centeredTerm,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm,sub_eq_zero]
  refine sum_congr rfl fun b hb => ?_
  calc
    _ = p b * B b * ∑ e ∈ S, p e * responseCoeff W b e := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    _ = _ := by rw [A.response_one sgn W resp b hb,mul_one]
end QD
end
end PartResponse

-- LogT.lean
section PartLogT
/-!
The exact change in log T for deletion of a four-label cell.
Deleted coordinates in the child have slack one and log zero.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h z : ι → ℝ} {m ρ : ℝ} {N : ℕ}

private lemma axis_total (bal : balance S p s) (zero : ∀ i, g i * s i = 0)
    (cnt : ∀ b ∈ S, along g b = 2) :
    ∑ i, g i = 2 * ∑ b ∈ S, p b := by
  have H (i : ι) : g i = g i * load S p i := by
    linarith only [zero i, congrArg (fun y : ℝ => g i * y) (bal i)]
  rw [sum_congr rfl (fun i _ => H i), dot_load, mul_sum]
  exact sum_congr rfl fun b hb => by rw [cnt b hb, mul_comm]

theorem childMass (A : Parent S p s g m ρ) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    ∑ b ∈ kept S e, update p h b = m-1 := by
  let v : ι → ℝ := fun i => |g i|
  have hz (i : ι) : v i * s i = 0 := by
    unfold v
    rcases mul_eq_zero.mp (A.gauge i) with h₀ | h₀ <;> simp [h₀]
  have hz' (i : ι) : trim v e i * nextSlack s e h i = 0 := by
    by_cases hi : i ∈ e
    · simp [trim, hi]
    · simp only [trim, nextSlack, if_neg hi, ← mul_assoc, hz, zero_mul]
  have hc : ∀ b ∈ kept S e, along (trim v e) b = 2 := by
    intro b hb
    rw [trimmed_along v hb]
    exact axesCount b (mem_filter.mp hb).1
  have hp := axis_total A.bal hz axesCount
  have hq := axis_total child hz' hc
  rw [trim_sum, show along v e = 2 from axesCount e he, hp, A.total] at hq
  linarith

/-- All hits are counted once except the pivot, which contributes four times. -/
theorem lost_identity (lin : LinearBoard S) (he : e ∈ S) (p : Finset ι → ℝ) :
    ∑ i ∈ e, load S p i = (∑ b ∈ lost S e, p b) + 3*p e := by
  have hleft : ∑ i ∈ e, load S p i = ∑ i, chi e i * load S p i := by
    simp [chi, ite_mul]
  rw [hleft, dot_load]
  have heq : ∀ b ∈ S, p b * along (chi e) b =
      (if ¬ Disjoint b e then p b else 0) + (if b = e then 3*p e else 0) := by
    intro b hb
    rw [chi_along]
    by_cases hd : Disjoint b e
    · have hne : b ≠ e := by
        intro h
        subst b
        have h₀ := disjoint_iff_inter_eq_empty.mp hd
        rw [inter_self] at h₀
        have h₄ := lin.1 e he
        simp [h₀] at h₄
      simp [disjoint_iff_inter_eq_empty.mp hd, hd, hne]
    · rw [if_pos hd]
      by_cases hbe : b = e
      · subst b
        rw [inter_self, lin.1 e he, if_pos rfl, Nat.cast_ofNat]
        ring
      · rw [meet_one lin he hb hbe hd, if_neg hbe, Nat.cast_one, mul_one, add_zero]
  rw [sum_congr rfl heq, sum_add_distrib, ← sum_filter, sum_ite_eq', if_pos he]
  rfl

private lemma slack_total {s : ι → ℝ} (bal : balance S p s) (hcard : ∀ b ∈ S, b.card = 4) :
    (∑ i, s i) + 4 * (∑ b ∈ S, p b) = ∑ _i : ι, (1:ℝ) := by
  rw [← movement_incidence hcard, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => bal i

private lemma survival_sum (h : ι → ℝ) (e : Finset ι) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), h i = ∑ i, h i - along h e := by
  rw [sum_filter, ← trim_sum]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ e <;> simp [hi,trim]

theorem potential_rewrite (A : Parent S p s g m ρ) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    potentialDelta S p s e h = 3 - 3*p e - ((∑ i, h i) - along h e) := by
  have hh := childMass A he axesCount child
  have h₁ := slack_total A.bal A.lin.1
  have h₂ := slack_total child (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
  rw [A.total] at h₁
  rw [hh] at h₂
  have hd : (∑ i, nextSlack s e h i) - ∑ i, s i =
      (∑ i ∈ e, load S p i) +
      (∑ i ∈ univ.filter (fun i => i ∉ e), s i * (exp (h i) - 1)) := by
    have hu : ∑ i ∈ e, load S p i =
        ∑ i ∈ univ.filter (fun i => i ∈ e), load S p i := by simp
    rw [hu, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ e
    · simp [nextSlack, hi]
      linarith only [A.bal i]
    · simp [nextSlack, hi, mul_sub]
  rw [lost_identity A.lin he] at hd
  have h₃ : (∑ b ∈ kept S e, p b) + (∑ b ∈ lost S e, p b) = m := by
    rw [kept, lost, sum_filter_add_sum_filter_not, A.total]
  rw [potentialDelta, sum_sub_distrib, sum_sub_distrib, survival_sum h e, hh]
  linarith only [h₁,h₂,hd,h₃]

def logT (N : ℕ) (z : ι → ℝ) :=
  log ((N.factorial : ℝ) / (N : ℝ)^N) - 2*N - ∑ i, z i

omit [Fintype ι] in
/-- The same child coordinates used in logT give the actual updated
weights, with deleted coordinates padded by zero. -/
theorem logT_child_weights (hz : ∀ b ∈ S, p b = exp (along z b))
    (h : ι → ℝ) (e : Finset ι) :
    ∀ b ∈ kept S e, update p h b = exp (along (trim (z+h) e) b) := by
  intro b hb
  rw [trimmed_along _ hb, update, hz _ (mem_filter.mp hb).1, ← exp_add]
  simp only [along, Pi.add_apply, sum_add_distrib]

omit [Fintype ι] in
/-- At each live diagonal, the updated slack is still the exponential
of its log. At deleted labels the slack is one, with corresponding log zero. -/
theorem logT_child_slacks (hz : ∀ i, s i = 0 ∨ s i = exp (z i))
    (h : ι → ℝ) (e : Finset ι) :
    ∀ i, nextSlack s e h i = 0 ∨ nextSlack s e h i = exp (trim (z+h) e i) := by
  intro i
  by_cases hi : i ∈ e
  · simp [nextSlack, trim, hi]
  · rcases hz i with hs | hs
    · simp [nextSlack, hi, hs]
    · simp [nextSlack, trim, hi, hs, exp_add]

private theorem factor_diff (hN : 2 ≤ N) :
    log (((N-1).factorial : ℝ) / ((N-1 : ℕ) : ℝ)^(N-1)) -
      log ((N.factorial : ℝ) / (N:ℝ)^N) =
      ((N:ℝ)-1) * log ((N:ℝ) / (N-1 : ℝ)) := by
  have hm : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : 0 < ((N-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : 0 < (N:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hf : (N.factorial : ℝ) = (N:ℝ) * ((N-1).factorial : ℝ) := by
    have hf' : N.factorial = N * (N-1).factorial := by
      cases N with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    exact_mod_cast hf'
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div hm.ne' hm'.ne', hf, log_mul hm.ne' (by positivity), log_pow, log_pow,
    Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  ring

theorem logT_exact (A : Parent S p s g (N:ℝ) ρ) (hN : 2 ≤ N) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (hz : ∀ b ∈ S, p b = exp (along z b))
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    logT (N-1) (trim (z+h) e) - logT N z - log (p e) =
      3*p e + potentialDelta S p s e h + (((N:ℝ)-1)*log ((N:ℝ) / ((N:ℝ)-1)) - 1) := by
  have hs : ∑ i, trim (z+h) e i = (∑ i, z i) + (∑ i, h i) - (along z e + along h e) := by
    rw [trim_sum]
    simp only [Pi.add_apply, along, sum_add_distrib]
  have hc : ((N-1 : ℕ) : ℝ) = (N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hf := factor_diff hN
  rw [hc] at hf
  unfold logT
  rw [hs, hc, potential_rewrite A he axesCount child, hz e he, log_exp]
  linarith only [hf]

/-- The factor left by the ratio of successive factorial normalizations.
The bounds are obtained using a lower bound for log and three terms
of the positive exponential series. -/
theorem logT_scalar {m : ℝ} (hm : 2 ≤ m) :
    |((m-1)*log (m/(m-1)) - 1) + 1/(2*m)| ≤ 1/(2 * m^2) := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have hm₂ : 0 < 2*m-1 := by linarith
  have hpos : 0 < m/(m-1) := by positivity
  have hlo : 2 / (2*m-1) ≤ log (m/(m-1)) := by
    have H := le_log_one_add_of_nonneg (show 0 ≤ 1 / (m-1) by positivity)
    rw [show 1 + 1 / (m-1) = m / (m-1) by field_simp; ring] at H
    have hp : 0 < 1 / (m-1) + 2 := by positivity
    apply le_trans _ H
    apply le_of_eq
    field_simp
    ring
  have hlo' : 1/m ≤ log (m/(m-1)) := by
    apply le_trans _ hlo
    rw [div_le_div_iff₀ hm₀ hm₂]
    linarith
  have hu : 0 ≤ log (m/(m-1)) := le_trans (by positivity) hlo'
  have hex := sum_le_exp_of_nonneg hu 3
  rw [exp_log hpos] at hex
  norm_num [Finset.sum_range_succ, Nat.factorial] at hex
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1/m by positivity) hlo' 2
  have hhi : log (m/(m-1)) ≤ 1/(m-1) - 1/(2*m^2) := by
    have h₀ : m/(m-1) = 1 + 1/(m-1) := by field_simp; ring
    have h₁ : (1/m)^2 = 2 * (1/(2*m^2)) := by field_simp
    linarith only [hsq, hex, h₀, h₁]
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hm₁.le
    have he : -(1/(2*m^2)) ≤ (m-1)*(2/(2*m-1)) - 1 + 1/(2*m) := by
      field_simp
      linarith
    linarith only [h,he]
  · have h := mul_le_mul_of_nonneg_left hhi hm₁.le
    have he : (m-1)*(1/(m-1)-1/(2*m^2)) - 1 + 1/(2*m) = 1/(2*m^2) := by
      field_simp
      ring
    linarith only [h,he]
end QD
end
end PartLogT

-- Energy.lean
section PartEnergy
/-! Quadratic form of the shifted parent. Positive slack transfers
coercivity on the axes to coercivity on all labels. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ}

theorem parentEnergy (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (x : ι → ℝ) :
    (∑ i, x i * shiftMap S p s g m x i) =
      (∑ i, s i * (x i)^2) + (∑ b ∈ S, p b * (along x b)^2) +
      (∑ i, g i*x i)^2/(2*m) := by
  have E : (∑ i, x i * ∑ b ∈ star S i, p b * along x b) =
      ∑ b ∈ S, p b * (along x b)^2 := by
    simp only [star,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]
    unfold along
    ring
  have G : (∑ i, x i * (g i * ((∑ j, g j * x j)/(2*m)))) =
      (∑ i, g i*x i)^2/(2*m) := by
    simp_rw [←mul_assoc]
    rw [←sum_mul]
    conv_lhs => arg 1; arg 2; ext i; rw [mul_comm]
    ring
  simp only [shiftMap_apply,shifted,action,mul_add,sum_add_distrib]
  rw [E,G]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

structure Core (S : Board ι) (p : Finset ι → ℝ) (R C : Finset ι) (P : ι → ι → ℝ) : Prop where
  disj : Disjoint R C
  row : ∀ b ∈ S, (b ∩ R).card = 1
  col : ∀ b ∈ S, (b ∩ C).card = 1
  entries : ∀ i ∈ R, ∀ j ∈ C, P i j = ∑ b ∈ S, if i ∈ b ∧ j ∈ b then p b else 0

variable {R C : Finset ι} {P : ι → ι → ℝ}

omit [Fintype ι] in
lemma coreRow (K : Core S p R C P) (i : ι) (hi : i ∈ R) :
    (∑ j ∈ C, P i j) = load S p i := by
  calc
    _ = ∑ j ∈ C, ∑ b ∈ S, if i ∈ b ∧ j ∈ b then p b else 0 :=
      sum_congr rfl fun j hj => K.entries i hi j hj
    _ = _ := by
      rw [sum_comm,load,star,sum_filter]
      apply sum_congr rfl
      intro b hb
      by_cases h : i ∈ b
      · simp only [h,true_and,if_true,sum_ite_mem,inter_comm C b,sum_const,K.col b hb,one_smul]
      · simp [h]

omit [Fintype ι] in
theorem axisMass (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ)
    (m ρ : ℝ) (R C : Finset ι) (P : ι → ι → ℝ) (A : Parent S p s g m ρ)
    (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j) ∧ (∀ i ∈ R, ∑ j ∈ C, P i j = 1) ∧
    (∀ j ∈ C, ∑ i ∈ R, P i j = 1) := by
  have K' : Core S p C R (fun j i => P i j) := by
    refine ⟨K.disj.symm,K.col,K.row,?_⟩
    intro j hj i hi
    rw [K.entries i hi j hj]
    simp only [and_comm]
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    rw [K.entries i hi j hj]
    exact sum_nonneg fun b hb => ite_nonneg (A.weights b hb).1 le_rfl
  · intro i hi
    rw [coreRow K i hi]
    have h := A.gauge i
    rw [hg,if_pos hi,if_neg (disjoint_left.mp K.disj hi)] at h
    linarith only [A.bal i,h]
  · intro j hj
    rw [coreRow K' j hj]
    have h := A.gauge j
    rw [hg,if_neg (disjoint_right.mp K.disj hj),if_pos hj] at h
    linarith only [A.bal j,h]

omit [Fintype ι] in
lemma coreExpand (K : Core S p R C P) (f : ι → ι → ℝ) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * f i j) =
    ∑ b ∈ S, p b * ∑ i ∈ b ∩ R, ∑ j ∈ b ∩ C, f i j := by
  have byRow (i : ι) (hi : i ∈ R) :
      (∑ j ∈ C, P i j * f i j) = ∑ b ∈ S, if i ∈ b then
        p b * ∑ j ∈ b ∩ C, f i j else 0 := by
    calc
      _ = ∑ j ∈ C, ∑ b ∈ S, (if i ∈ b ∧ j ∈ b then p b else 0) * f i j := by
        apply sum_congr rfl
        intro j hj
        rw [K.entries i hi j hj,sum_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        by_cases h : i ∈ b
        · simp only [h,true_and,if_true,ite_mul,zero_mul,sum_ite_mem,inter_comm C b,mul_sum]
        · simp [h]
  rw [sum_congr rfl byRow,sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_mem,inter_comm R b,mul_sum]

omit [Fintype ι] in
lemma coreCell (K : Core S p R C P) (x : ι → ℝ) (b : Finset ι) (hb : b ∈ S)
    (hc : b.card = 4) :
    (∑ i ∈ b ∩ R, ∑ j ∈ b ∩ C, (x i + x j)^2) ≤
    2*(along x b)^2 + 4*(∑ i ∈ b \ (R ∪ C), (x i)^2) := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (K.row b hb)
  obtain ⟨j,hj⟩ := card_eq_one.mp (K.col b hb)
  have ir : i ∈ R := (mem_inter.mp (hi.symm ▸ mem_singleton_self i : i ∈ b ∩ R)).2
  have jc : j ∈ C := (mem_inter.mp (hj.symm ▸ mem_singleton_self j : j ∈ b ∩ C)).2
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp K.disj ir jc
  have base : b ∩ (R ∪ C) = {i,j} := by rw [inter_union_distrib_left,hi,hj]; simp
  have count := card_inter_add_card_sdiff b (R ∪ C)
  rw [hc,base,card_pair ne] at count
  have two : (b \ (R ∪ C)).card = 2 := by omega
  have Y := sum_inter_add_sum_sdiff b (R ∪ C) x
  rw [base,sum_pair ne] at Y
  have Z := Finset.sum_mul_sq_le_sq_mul_sq (b \ (R ∪ C)) (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,two,Nat.cast_ofNat] at Z
  rw [hi,hj,sum_singleton,sum_singleton,along,←Y]
  linarith only [Z,sq_nonneg (x i+x j+2*(∑ k ∈ b \ (R ∪ C), x k))]

lemma diagCost (A : Parent S p s g m ρ) (x : ι → ℝ) (T : Finset ι) :
    (∑ b ∈ S, p b * ∑ i ∈ b \ T, (x i)^2) ≤ ∑ i ∈ Tᶜ, (x i)^2 := by
  calc
    _ = ∑ i ∈ Tᶜ, load S p i * (x i)^2 := by
      simp only [load,star,sum_filter,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro b _
      have h : Tᶜ ∩ b = b \ T := by ext i; simp [and_comm]
      simp only [ite_mul,zero_mul,sum_ite_mem,h,mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h : load S p i ≤ 1 := by linarith only [A.bal i,A.slack i]
      exact mul_le_of_le_one_left (sq_nonneg _) h

theorem axisCost (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m ρ : ℝ)
    (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ)
    (A : Parent S p s g m ρ) (K : Core S p R C P) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) ≤
      2*(∑ b ∈ S, p b * (along x b)^2) + 4*(∑ i ∈ ((R ∪ C)ᶜ), (x i)^2) := by
  rw [coreExpand K (fun i j => (x i+x j)^2)]
  calc
    _ ≤ ∑ b ∈ S, p b * (2*(along x b)^2 + 4*(∑ i ∈ b \ (R ∪ C), (x i)^2)) :=
      sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (coreCell K x b hb (A.lin.1 b hb))
        (A.weights b hb).1
    _ = 2*(∑ b ∈ S, p b * (along x b)^2) +
        4*(∑ b ∈ S, p b * ∑ i ∈ b \ (R ∪ C), (x i)^2) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ _ := by linarith only [diagCost A x (R ∪ C)]

end QD
end
end PartEnergy

-- Mask.lean
section PartMask
/-! A support of ordinary squares with explicit masks for the active axes.
The fixed universe still contains all original labels. The row-column
matrix uses zero for a missing square. -/
noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R C : Finset (Fin n)}
variable {p : Finset (Label n) → ℝ} {s : Label n → ℝ} {ρ : ℝ}

def Masked (T : Finset (Square n)) (R C : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, x.1 ∈ R ∧ x.2 ∈ C

def rowTag (i : Fin n) : Label n := .inl (.inl i)
def colTag (j : Fin n) : Label n := .inl (.inr j)
def rows (R : Finset (Fin n)) := R.image rowTag
def cols (C : Finset (Fin n)) := C.image colTag

def signed (R C : Finset (Fin n)) (i : Label n) : ℝ :=
  (if i ∈ rows R then 1 else 0) - (if i ∈ cols C then 1 else 0)

def matrix (T : Finset (Square n)) (p : Finset (Label n) → ℝ) :
    Label n → Label n → ℝ
  | .inl (.inl i), .inl (.inr j) => if (i,j) ∈ T then p (labels (i,j)) else 0
  | _, _ => 0

@[simp] lemma rowsCard (R : Finset (Fin n)) : (rows R).card = R.card := by
  apply card_image_of_injective
  intro i j h
  simpa [rowTag] using h

@[simp] lemma colsCard (C : Finset (Fin n)) : (cols C).card = C.card := by
  apply card_image_of_injective
  intro i j h
  simpa [colTag] using h

lemma axisDisjoint (R C : Finset (Fin n)) : Disjoint (rows R) (cols C) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  simp [cols,rowTag,colTag] at hj

lemma tagInters (h : Masked T R C) (x : Square n) (hx : x ∈ T) :
    labels x ∩ rows R = {rowTag x.1} ∧ labels x ∩ cols C = {colTag x.2} := by
  obtain ⟨hr,hc⟩ := h x hx
  constructor <;> ext l <;> rcases l with (l|l)|(l|l) <;>
    simp [labels,rows,cols,rowTag,colTag,hr,hc]

lemma axesCount (h : Masked T R C) :
    ∀ b ∈ support T, along (fun i => |signed R C i|) b = 2 := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := h x hx
  simp [along,labels,signed,rows,cols,rowTag,colTag,hr,hc]
  norm_num

lemma axisCancellation (h : Masked T R C) :
    ∀ b ∈ support T, along (signed R C) b = 0 := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := tagInters h x hx
  simp only [along,signed,sum_sub_distrib,sum_ite_mem,hr,hc,sum_singleton,sub_self]

lemma matrixExpansion (T : Finset (Square n)) (p : Finset (Label n) → ℝ)
    (i j : Fin n) :
    matrix T p (rowTag i) (colTag j) =
    ∑ b ∈ support T, if rowTag i ∈ b ∧ colTag j ∈ b then p b else 0 := by
  unfold support
  rw [sum_image labelsInjective.injOn]
  have z (x : Square n) (hne : x ≠ (i,j)) :
      ¬(rowTag i ∈ labels x ∧ colTag j ∈ labels x) := by
    simp only [rowTag,colTag,labels,mem_insert,Sum.inl.injEq,Sum.inr.injEq,
      mem_singleton]
    intro H
    rcases x with ⟨a,b⟩
    simp at H
    exact hne (Prod.ext H.1.symm H.2.symm)
  by_cases hx : (i,j) ∈ T
  · rw [sum_eq_single (i,j)]
    · simp [matrix,rowTag,colTag,hx,labels]
    · intro x _ hne; exact if_neg (z x hne)
    · exact fun h => False.elim (h hx)
  · rw [sum_eq_zero]
    · simp [matrix,rowTag,colTag,hx]
    · intro x h
      exact if_neg (z x (fun e => hx (e ▸ h)))

theorem core (h : Masked T R C) (p : Finset (Label n) → ℝ) :
    Core (support T) p (rows R) (cols C) (matrix T p) := by
  refine ⟨axisDisjoint R C,?_,?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [(tagInters h x hx).1,card_singleton]
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [(tagInters h x hx).2,card_singleton]
  · intro i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact matrixExpansion T p a b

theorem trimSigned (R C : Finset (Fin n)) (x : Square n) :
    trim (signed R C) (labels x) = signed (R.erase x.1) (C.erase x.2) := by
  ext i
  rcases i with (i|i)|(i|i)
  · by_cases hi : i = x.1 <;> simp [trim,signed,labels,rows,cols,rowTag,colTag,hi]
  · by_cases hi : i = x.2 <;> simp [trim,signed,labels,rows,cols,rowTag,colTag,hi]
  · simp [trim,signed,labels,rows,cols,rowTag,colTag]
  · simp [trim,signed,labels,rows,cols,rowTag,colTag]

theorem removeMasked (h : Masked T R C) (x : Square n) :
    Masked (remove T x) (R.erase x.1) (C.erase x.2) := by
  intro y hy
  obtain ⟨hy,h1,h2,_⟩ := mem_filter.mp hy
  exact ⟨mem_erase.mpr ⟨h1,(h y hy).1⟩,mem_erase.mpr ⟨h2,(h y hy).2⟩⟩

theorem removeSizes (h : Masked T R C) {x : Square n} (hx : x ∈ T) :
    (R.erase x.1).card = R.card - 1 ∧ (C.erase x.2).card = C.card - 1 :=
  ⟨card_erase_of_mem (h x hx).1,card_erase_of_mem (h x hx).2⟩

theorem removedCore (h : Masked T R C) (x : Square n) (p' : Finset (Label n) → ℝ) :
    Core (kept (support T) (labels x)) p'
      (rows (R.erase x.1)) (cols (C.erase x.2)) (matrix (remove T x) p') := by
  rw [delete]
  exact core (removeMasked h x) p'

theorem parent (h : Masked T R C)
    (bal : balance (support T) p s)
    (slack : ∀ i, 0 ≤ s i)
    (zero : ∀ i ∈ rows R ∪ cols C, s i = 0)
    (wt : ∀ x ∈ T, 0 ≤ p (labels x) ∧ p (labels x) ≤ ρ) :
    Parent (support T) p s (signed R C) R.card ρ := by
  have K := core h p
  refine ⟨linear T,bal,slack,?_,?_,axisCancellation h,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact wt x hx
  · have all (i : Label n) (hi : i ∈ rows R) : load (support T) p i = 1 := by
      have z := zero i (mem_union.mpr (Or.inl hi))
      simpa only [z,zero_add] using bal i
    calc
      _ = ∑ i ∈ rows R, load (support T) p i := by
        simp only [load,star,sum_filter]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        rw [sum_ite_mem,inter_comm,sum_const,K.row b hb,one_smul]
      _ = _ := by rw [sum_congr rfl all,sum_const,rowsCard,nsmul_eq_mul,mul_one]
  · intro i
    by_cases h0 : i ∈ rows R ∪ cols C
    · rw [zero i h0,zero_mul]
    · simp only [mem_union,not_or] at h0
      simp [signed,h0.1,h0.2]

/-- Counting common columns in the original coordinates supplies the
    two cell witnesses for the common-mass bound on the label matrix. -/
theorem witnesses {d : ℝ} (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ U : Finset (Fin n),
    U ⊆ C ∧ d ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ a ∈ rows R, ∀ a' ∈ rows R, ∃ V : Finset (Label n), V ⊆ cols C ∧
      d ≤ (V.card : ℝ) ∧ ∀ c ∈ V,
      (∃ b ∈ support T, a ∈ b ∧ c ∈ b) ∧ (∃ b ∈ support T, a' ∈ b ∧ c ∈ b) := by
  intro a ha a' ha'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha'
  obtain ⟨U,sub,sz,w⟩ := overlap i hi l hl
  refine ⟨cols U,image_subset_image sub,by rw [colsCard]; exact sz,?_⟩
  intro c hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  refine ⟨⟨labels (i,j),mem_image_of_mem _ (w j hj).1,?_⟩,
          ⟨labels (l,j),mem_image_of_mem _ (w j hj).2,?_⟩⟩ <;>
    simp [labels,rowTag,colTag]

end QD.Queens
end
end PartMask

-- Overlap.lean
section PartOverlap
/-! Quantitative spectral gap for a balanced bipartite core. R and C
    are the currently active finite sets, with zeros allowed in P. -/

namespace QD
open Finset
variable {ι : Type}

/-- If two rows have a common set of at least κ*m columns, with each
    weight at least c/m there, they share at least κ*c mass. -/
theorem commonMass (C T : Finset ι) (u v : ι → ℝ) (m κ c : ℝ)
    (hm : 0 < m) (hc : 0 ≤ c) (hT : T ⊆ C) (size : κ*m ≤ (T.card : ℝ))
    (hu : ∀ j ∈ C, 0 ≤ u j) (hv : ∀ j ∈ C, 0 ≤ v j)
    (lo : ∀ j ∈ T, c/m ≤ u j ∧ c/m ≤ v j) :
    κ*c ≤ ∑ j ∈ C, min (u j) (v j) := by
  calc
    _ = (κ*m)*(c/m) := by field_simp
    _ ≤ (T.card : ℝ)*(c/m) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ _j ∈ T, c/m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, min (u j) (v j) :=
      sum_le_sum fun j hj => le_min (lo j hj).1 (lo j hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT fun j hj _ => le_min (hu j hj) (hv j hj)

/-- Weighted summation on the active row and column supports. -/
theorem marginals (R C : Finset ι) (P : ι → ι → ℝ) (u v : ι → ℝ)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * (u i + v j)) =
      (∑ i ∈ R, u i) + (∑ j ∈ C, v j) := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [← sum_mul, row i hi, one_mul]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul, col j hj, one_mul]

private theorem meanEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m : ℝ)
    (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    ((∑ i ∈ R, x i) + (∑ j ∈ C, x j))^2 ≤
      m * (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
  rw [← marginals R C P x x row col]
  have hc : (∑ _i ∈ R, (1:ℝ)) = m := by rw [sum_const, nsmul_eq_mul, mul_one, rc]
  rw [← hc]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; norm_num
  · intro i hi
    exact sum_nonneg fun j hj => mul_nonneg (pos i hi j hj) (sq_nonneg _)
  · intro i hi
    rw [← row i hi]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact pos i hi
    · exact fun j hj => mul_nonneg (pos i hi j hj) (sq_nonneg _)
    · intro j _
      exact le_of_eq (by ring)

private theorem pairEnergy (C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (θ : ℝ)
    (i l : ι) (pi : ∀ j ∈ C, 0 ≤ P i j) (pl : ∀ j ∈ C, 0 ≤ P l j)
    (common : θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    θ * (x i - x l)^2 ≤
      2 * (∑ j ∈ C, P i j * (x i+x j)^2) + 2 * (∑ j ∈ C, P l j * (x l+x j)^2) := by
  refine (mul_le_mul_of_nonneg_right common (sq_nonneg _)).trans ?_
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let z := min (P i j) (P l j)
  have hz : 0 ≤ z := le_min (pi j hj) (pl j hj)
  have h : (x i - x l)^2 ≤ 2*(x i+x j)^2 + 2*(x l+x j)^2 := by
    nlinarith [sq_nonneg ((x i+x j)+(x l+x j))]
  calc
    _ ≤ z * (2*(x i+x j)^2 + 2*(x l+x j)^2) := mul_le_mul_of_nonneg_left h hz
    _ = 2*(z * (x i+x j)^2) + 2*(z * (x l+x j)^2) := by ring
    _ ≤ _ := by
      have h₁ : z ≤ P i j := min_le_left _ _
      have h₂ : z ≤ P l j := min_le_right _ _
      gcongr

private theorem pairVariance (R : Finset ι) (x : ι → ℝ) (m : ℝ)
    (rc : (R.card : ℝ) = m) :
    (∑ i ∈ R, ∑ l ∈ R, (x i - x l)^2) =
      2 * m * (∑ i ∈ R, (x i)^2) - 2 * (∑ i ∈ R, x i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, rc,
    ← mul_sum, ← sum_mul]
  ring

private theorem varianceEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m θ : ℝ)
    (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    θ * (2*m*(∑ i ∈ R, (x i)^2) - 2*(∑ i ∈ R, x i)^2) ≤
      4*m*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
  let e (i : ι) := ∑ j ∈ C, P i j * (x i+x j)^2
  rw [← pairVariance R x m rc]
  calc
    _ ≤ ∑ i ∈ R, ∑ l ∈ R, (2 * e i + 2 * e l) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum fun l hl => pairEnergy C P x θ i l (pos i hi) (pos l hl) (common i hi l hl)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, rc, ← mul_sum]
      unfold e
      ring

private theorem columnEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    (∑ j ∈ C, (x j)^2) ≤
      2*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) + 2*(∑ i ∈ R, (x i)^2) := by
  have ha := marginals R C P (fun i => (-2)*(x i)^2) (fun j => (x j)^2) row col
  have hb : (∑ i ∈ R, ∑ j ∈ C, P i j * ((-2)*(x i)^2+(x j)^2)) ≤
      2*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm 2 (P i j)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2*x i + x j)]) (pos i hi j hj)
  rw [ha, ← mul_sum] at hb
  linarith

/-- A common positive mass in every pair of active rows gives a lower
    bound after penalizing the constant signed axis direction. The two
    marginal hypotheses automatically force matching total masses. -/
theorem axisGap (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m θ : ℝ)
    (hm : 0 < m) (ht : 0 < θ) (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    (∑ i ∈ R, (x i)^2) + (∑ j ∈ C, (x j)^2) ≤
      (6/θ+4) * (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) +
      3 * ((∑ i ∈ R, x i) - (∑ j ∈ C, x j))^2 / (2*m) := by
  let E := ∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2
  let u := ∑ i ∈ R, x i
  let v := ∑ j ∈ C, x j
  let U := ∑ i ∈ R, (x i)^2
  let V := ∑ j ∈ C, (x j)^2
  have h₁ : θ * (2*m*U - 2*u^2) ≤ 4*m*E := varianceEnergy R C P x m θ rc pos common
  have h₂ : (u+v)^2 ≤ m*E := meanEnergy R C P x m rc pos row col
  have h₃ : V ≤ 2*E + 2*U := columnEnergy R C P x pos row col
  have h₄ : 2*u^2 ≤ m*E + (u-v)^2 := by nlinarith [sq_nonneg v]
  have h₅ : U ≤ (2/θ + 1/2) * E + (u-v)^2 / (2*m) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₄ ht.le]
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₂) hm
  change U + V ≤ (6/θ+4) * E + 3 * (u-v)^2/(2*m)
  simp only [div_eq_mul_inv] at h₅ ⊢
  linarith
end QD
end PartOverlap

-- Spectral.lean
section PartSpectral
/-! An explicit gap on active supports from common column mass
    and a positive lower bound on diagonal slack. -/

noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ θ δ : ℝ}
variable {R C : Finset ι} {P : ι → ι → ℝ}

def gapConstant (θ δ : ℝ) : ℝ := 1 / ((6/θ+4)*(2+4/δ) + 3 + 1/δ)

theorem gapConstant_pos (ht : 0 < θ) (hd : 0 < δ) :
    0 < gapConstant θ δ := by unfold gapConstant; positivity

omit [Fintype ι] in
private theorem axisCount {T : Finset ι} (A : Parent S p s g m ρ)
    (ht : ∀ b ∈ S, (b ∩ T).card = 1) (hg : ∀ i ∈ T, g i ≠ 0) :
    (T.card : ℝ) = m := by
  have hload (i : ι) (hi : i ∈ T) : load S p i = 1 := by
    have hs := (mul_eq_zero.mp (A.gauge i)).resolve_right (hg i hi)
    simpa [hs] using A.bal i
  calc
    _ = ∑ i ∈ T, load S p i := by
      simp only [sum_congr rfl hload, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ b ∈ S, p b := by
      simp only [load, star, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_ite_mem, inter_comm, sum_const, ht b hb]
      simp
    _ = m := A.total

omit [Fintype ι] in
theorem axisCards (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (R.card : ℝ) = m ∧ (C.card : ℝ) = m := by
  constructor
  · apply axisCount A K.row
    intro i hi
    simp [hg i, hi, disjoint_left.mp K.disj hi]
  · apply axisCount A K.col
    intro i hi
    simp [hg i, hi, disjoint_left.mp K.disj.symm hi]

theorem gaugeBounds (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∑ i, |g i| = 2*m) ∧ (∀ i, |g i| ≤ 1) := by
  have ha (i : ι) : |g i| = (if i ∈ R ∪ C then 1 else 0) := by
    by_cases h : i ∈ R
    · simp [hg i,h,disjoint_left.mp K.disj h]
    · by_cases hc : i ∈ C <;> simp [hg i,h,hc]
  obtain ⟨hr,hc⟩ := axisCards A K hg
  constructor
  · simp only [ha, sum_ite_mem, univ_inter, sum_const, card_union_of_disjoint K.disj,
      nsmul_eq_mul, Nat.cast_add, hr,hc]
    ring
  · intro i
    rw [ha]
    split <;> norm_num

private theorem signedSum (x : ι → ℝ)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∑ i, g i*x i) = (∑ i ∈ R, x i) - (∑ i ∈ C, x i) := by
  simp only [hg, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_mem, univ_inter]

private theorem combine (ht : 0 < θ) (hd : 0 < δ)
    {U V A D H G : ℝ} (hd0 : 0 ≤ D) (hh0 : 0 ≤ H) (hg0 : 0 ≤ G)
    (dslack : δ*V ≤ D) (cost : A ≤ 2*H + 4*V) (core : U ≤ (6/θ+4)*A + 3*G) :
    gapConstant θ δ * (U+V) ≤ D+H+G := by
  let E := D + H + G
  have hV : V ≤ 1/δ*E := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
    unfold E
    linarith
  have hA : A ≤ (2+4/δ)*E := by
    have hH : H ≤ E := by unfold E; linarith
    simp only [div_eq_mul_inv] at hV ⊢
    linarith
  have hG : G ≤ E := by unfold E; linarith
  have hu : U ≤ (6/θ+4)*((2+4/δ)*E) + 3*E := by
    refine core.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hA (by positivity)
    · exact mul_le_mul_of_nonneg_left hG (by norm_num)
  change gapConstant θ δ * (U+V) ≤ E
  unfold gapConstant
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith only [hu, hV]

/-- Positive slack controls every nonaxis coordinate. Common column mass
    controls the axes after the signed direction is penalized. -/
theorem parentGap (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m) (ht : 0 < θ) (hd : 0 < δ)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0))
    (slack : ∀ i ∈ (R ∪ C)ᶜ, δ ≤ s i)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j))
    (x : ι → ℝ)
    : gapConstant θ δ * (∑ i, (x i)^2) ≤ ∑ i, x i * shiftMap S p s g m x i := by
  obtain ⟨pos,row,col⟩ := axisMass S p s g m ρ R C P A K hg
  have cost := axisCost S p s g m ρ R C P x A K
  have he := axisGap R C P x m θ hm ht (axisCards A K hg).1 pos row col common
  rw [← signedSum x hg, mul_div_assoc] at he
  have hs : δ * (∑ i ∈ (R ∪ C)ᶜ, (x i)^2) ≤ ∑ i, s i * (x i)^2 := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((R ∪ C)ᶜ))
      (fun i _ _ => mul_nonneg (A.slack i) (sq_nonneg _)))
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (slack i hi) (sq_nonneg _)
  rw [parentEnergy, ← sum_add_sum_compl (R ∪ C) (fun i => (x i)^2), sum_union K.disj]
  exact combine ht hd (sum_nonneg fun i _ => mul_nonneg (A.slack i) (sq_nonneg _))
    (sum_nonneg fun b hb => mul_nonneg (A.weights b hb).1 (sq_nonneg _))
    (by positivity) hs cost he

end QD
end
end PartSpectral

-- Corollaries.lean
section PartCorollaries
/-! Eliminating the gauge-scale assumption and obtaining overlap mass
    directly from nonempty cell intersections. -/

noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ κ c : ℝ}
variable {R C : Finset ι} {P : ι → ι → ℝ}

theorem coreNeighbour (K : Core S p R C P) {i j : ι} (hi : i ∈ R) (hj : j ∈ C) :
    P i j = neighbour S p i j := by
  have hn : j ≠ i := fun h => disjoint_left.mp K.disj hi (h ▸ hj)
  rw [K.entries i hi j hj, neighbour, star, sum_filter]
  apply sum_congr rfl
  intro b _
  simp [mem_erase, hn, ite_and]

private theorem capAtScale (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    1 ≤ ρ*m := by
  obtain ⟨hr,hc⟩ := axisCards A K hg
  have hp : (0:ℝ) < R.card := hr.symm ▸ hm
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  have hρ : 0 ≤ ρ := by
    by_contra! h
    have hh : (∑ b ∈ S, p b) ≤ 0 :=
      sum_nonpos fun b hb => (A.weights b hb).2.trans h.le
    exact (not_le_of_gt hm) (A.total ▸ hh)
  have row := (axisMass S p s g m ρ R C P A K hg).2.1
  calc
    _ = ∑ j ∈ C, P i j := (row i hi).symm
    _ ≤ ∑ _j ∈ C, ρ := by
      apply sum_le_sum
      intro j hj
      rw [coreNeighbour K hi hj]
      exact (neighbourCap A hρ i j).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_comm]

theorem capFloor (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    1/(2*m) ≤ ρ := by
  have h := capAtScale A K hm hg
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem cellWeight (A : Parent S p s g m ρ) (K : Core S p R C P)
    {i j : ι} (hi : i ∈ R) (hj : j ∈ C) {b : Finset ι} (hb : b ∈ S)
    (h : i ∈ b ∧ j ∈ b) : p b ≤ P i j := by
  rw [K.entries i hi j hj]
  let w (e : Finset ι) := if i ∈ e ∧ j ∈ e then p e else 0
  have hn : ∀ e ∈ S, 0 ≤ w e := by
    intro e he
    unfold w
    split
    · exact (A.weights e he).1
    · exact le_rfl
  have ht := single_le_sum hn hb
  have he : w b = p b := if_pos h
  exact he.symm.le.trans ht

theorem commonColumns (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0))
    (hc : 0 ≤ c) (lower : ∀ b ∈ S, c/m ≤ p b)
    (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ T : Finset ι, T ⊆ C ∧ κ*m ≤ (T.card : ℝ) ∧
      ∀ j ∈ T, (∃ b ∈ S, i ∈ b ∧ j ∈ b) ∧ (∃ b ∈ S, l ∈ b ∧ j ∈ b)) :
    ∀ i ∈ R, ∀ l ∈ R, κ*c ≤ ∑ j ∈ C, min (P i j) (P l j) := by
  have pos := (axisMass S p s g m ρ R C P A K hg).1
  intro i hi l hl
  obtain ⟨T,sub,size,pairs⟩ := overlap i hi l hl
  apply commonMass C T (P i) (P l) m κ c hm hc sub size (pos i hi) (pos l hl)
  intro j hj
  obtain ⟨⟨b,hb,hb'⟩,⟨e,he,he'⟩⟩ := pairs j hj
  exact ⟨(lower b hb).trans (cellWeight A K hi (sub hj) hb hb'),
         (lower e he).trans (cellWeight A K hl (sub hj) he he')⟩

end QD
end
end PartCorollaries

-- OneQueen.lean
section PartOneQueen
/-! A one-step theorem for any ordinary residual board. Only pre-deletion
regularity is required. Coordinates indexed by the original labels remain
in the ambient type, and deleted labels carry zero logs and unit slack. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h w : ι → ℝ} {N : ℕ} {K C γ : ℝ}

def tChange (N : ℕ) (z : ι → ℝ) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) :=
  logT (N-1) (trim (z+h) e) - logT N z - log (p e)

def tLead (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (e : Finset ι) (w : ι → ℝ) :=
  6*p e - workTerm S p e w - 1/m

def sChange (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) :=
  sqMass (kept S e) (update p h) - sqMass S p

structure Outcome (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (e : Finset ι)
    (N : ℕ) (C K : ℝ) (h w : ι → ℝ) : Prop where
  step : UniformStep S p s g e N C K h w
  mass : ∑ b ∈ kept S e, update p h b = (N:ℝ)-1
  weights : ∀ b ∈ kept S e, update p h b = exp (along (trim (z+h) e) b)
  slacks : ∀ i, nextSlack s e h i = 0 ∨ nextSlack s e h i = exp (trim (z+h) e i)
  one : ∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*(8*K*C)
  terr : |2*tChange N z p e h - tLead S p N e w| ≤ (potConstant C K + 1)/(N:ℝ)^2
  serr : |sChange S p e h - sqLead S p e w| ≤ sqConstant C K/(N:ℝ)^2

theorem Regular.outcome (A : Regular S p s g N C γ)
    (hz : ∀ b ∈ S, p b = exp (along z b))
    (hsl : ∀ i, s i = 0 ∨ s i = exp (z i))
    (large : threshold C (invConstant C γ) ≤ N)
    (he : e ∈ S) :
    ∃ h w, Outcome S p s g z e N C (invConstant C γ) h w := by
  obtain ⟨h,w,H⟩ := A.step he large
  obtain ⟨hk,_,box,_⟩ := A.parameters large rfl
  have hm : 0 < (N:ℝ) := by linarith [A.size]
  have hN : 2 ≤ N := by
    have hh : 1 < N := by exact_mod_cast A.size
    omega
  have hc : 0 < C := by linarith [A.cap]
  obtain ⟨one,cost,sq⟩ := uniform_errors A.toParent he hm hc hk box H
  refine ⟨h,w,H,childMass A.toParent he A.axesCount H.balanced,logT_child_weights hz h e,
    logT_child_slacks hsl h e,one,?_,sq⟩
  have scalar := logT_scalar (m:=(N:ℝ)) (by exact_mod_cast hN)
  have heq : (potConstant C (invConstant C γ) + 1)/(N:ℝ)^2 =
      potConstant C (invConstant C γ)/(N:ℝ)^2 + 2*(1/(2*(N:ℝ)^2)) := by field_simp
  rw [heq,tChange,logT_exact A.toParent hN he A.axesCount hz H.balanced,tLead]
  rw [abs_le] at scalar cost ⊢
  rw [show 1/(N:ℝ) = 2*(1/(2*(N:ℝ))) by field_simp]
  constructor <;> linarith only [cost,scalar]

namespace Queens
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s₀ z₀ : Label n → ℝ} {c δ κ : ℝ}

/-- The bounds concern active rows/columns of the original ordinary board.
Weights off the support have no effect. -/
structure Margins (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s₀ z₀ : Label n → ℝ) (C c δ κ : ℝ) : Prop where
  mask : Masked T R U
  size : 2 ≤ R.card
  caps : 1 ≤ C
  lo : 0 < c
  floor : 0 < δ
  overlap : 0 < κ
  bal : balance (support T) P s₀
  axis : ∀ i ∈ rows R ∪ cols U, s₀ i = 0
  diag : ∀ i ∈ (rows R ∪ cols U)ᶜ, δ ≤ s₀ i ∧ s₀ i = exp (z₀ i)
  logs : ∀ x ∈ T, P (labels x) = exp (along z₀ (labels x))
  weights : ∀ x ∈ T, c/R.card ≤ P (labels x) ∧ P (labels x) ≤ C/R.card
  pairs : ∀ i ∈ R, ∀ l ∈ R, ∃ V : Finset (Fin n), V ⊆ U ∧
    κ*(R.card:ℝ) ≤ (V.card:ℝ) ∧ ∀ j ∈ V, (i,j) ∈ T ∧ (l,j) ∈ T

theorem Margins.regular (A : Margins T R U P s₀ z₀ C c δ κ) :
    Regular (support T) P s₀ (signed R U) R.card C (gapConstant (κ*c) δ) := by
  have hm : 1 < (R.card:ℝ) := by exact_mod_cast (show 1 < R.card from A.size)
  have hm0 : 0 < (R.card:ℝ) := by linarith
  have nn (i : Label n) : 0 ≤ s₀ i := by
    by_cases hi : i ∈ rows R ∪ cols U
    · exact (A.axis _ hi).ge
    · exact A.floor.le.trans (A.diag i (mem_compl.mpr hi)).1
  have B := parent A.mask A.bal nn A.axis (ρ:=C/R.card) (fun x hx =>
    ⟨(A.logs x hx).symm ▸ (exp_pos _).le,(A.weights _ hx).2⟩)
  have J := core A.mask P
  have bg := gaugeBounds B J (fun _ => rfl)
  have hlo : ∀ b ∈ support T, c/R.card ≤ P b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (A.weights _ hx).1
  have common := commonColumns B J hm0 (fun _ => rfl) A.lo.le hlo (κ:=κ) (witnesses A.pairs)
  exact ⟨B,hm,A.caps,gapConstant_pos (mul_pos A.overlap A.lo) A.floor,
    bg.1,bg.2,axesCount A.mask,
    parentGap B J hm0 (mul_pos A.overlap A.lo) A.floor (fun _ => rfl)
      (fun i hi => (A.diag i hi).1) common⟩

def boardK (C c δ κ : ℝ) := invConstant C (gapConstant (κ*c) δ)

/-- Executing the actual geometric deletion, at every pivot. -/
theorem oneQueen (A : Margins T R U P s₀ z₀ C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (x : Square n) (hx : x ∈ T) :
    ∃ h w, Outcome (support T) P s₀ (signed R U) z₀ (labels x)
      R.card C (boardK C c δ κ) h w ∧
      balance (support (remove T x)) (update P h) (nextSlack s₀ (labels x) h) ∧
      (∑ b ∈ support (remove T x), update P h b) = (R.card:ℝ)-1 ∧
      Masked (remove T x) (R.erase x.1) (U.erase x.2) := by
  have hl : ∀ b ∈ support T, P b = exp (along z₀ b) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact A.logs _ hy
  have hs : ∀ i, s₀ i = 0 ∨ s₀ i = exp (z₀ i) := by
    intro i
    by_cases hi : i ∈ rows R ∪ cols U
    · exact Or.inl (A.axis i hi)
    · exact Or.inr (A.diag _ (mem_compl.mpr hi)).2
  obtain ⟨h,w,H⟩ := A.regular.outcome hl hs large (e:=labels x) (mem_image_of_mem _ hx)
  rw [← delete]
  exact ⟨h,w,H,H.step.balanced,H.mass,removeMasked A.mask x⟩
end Queens
end QD
end
end PartOneQueen

-- Drift.lean
section PartDrift
/-! Conditional mean of the actual predictor. The determinant comparison
is a separate mathematical obligation. All logarithms are natural. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h w : ι → ℝ} {N : ℕ} {m C γ K : ℝ}

def gammaDet (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) :=
  Matrix.det (LinearMap.toMatrix' (shiftMap S p s g m))

theorem Regular.det_ne (A : Regular S p s g m C γ) : gammaDet S p s g m ≠ 0 := by
  let M := LinearMap.toMatrix' (shiftMap S p s g m)
  have hi : Function.Injective M.mulVec := by
    intro x y heq
    unfold M at heq
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at heq
    exact A.injective heq
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

def logF (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (N : ℕ) :=
  logT N z + (Real.log 2 - Real.log (gammaDet S p s g N))/2 - 3*sqMass S p/2

def drift (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (N : ℕ)
    (e : Finset ι) (h : ι → ℝ) :=
  logF (kept S e) (update p h) (nextSlack s e h) (trim g e) (trim (z+h) e) (N-1)
   - logF S p s g z N - Real.log (p e)

def gammaChange (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (N : ℕ)
    (e : Finset ι) (h : ι → ℝ) :=
  Real.log (gammaDet (kept S e) (update p h) (nextSlack s e h) (trim g e) (N-1 : ℕ))
    - Real.log (gammaDet S p s g N)

def targetChange (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (e : Finset ι) (w : ι → ℝ) :=
  tLead S p m e w - 3*sqLead S p e w

def remainderConstant (C K : ℝ) := potConstant C K + 1 + 3*sqConstant C K

/-- All of the single-deletion error except the change of log determinant. -/
theorem Outcome.predictor (H : Outcome S p s g z e N C K h w) :
    |2*drift S p s g z N e h + (gammaChange S p s g N e h - targetChange S p N e w)| ≤
      remainderConstant C K/(N:ℝ)^2 := by
  have ht := H.terr
  have hs := H.serr
  rw [abs_le] at ht hs ⊢
  unfold remainderConstant
  rw [add_div, mul_div_assoc]
  unfold drift logF gammaChange targetChange
  unfold tChange at ht
  unfold sChange at hs
  constructor <;> linarith only [ht,hs]

def mean (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (F : Finset ι → ℝ) :=
  (∑ e ∈ S, p e * F e) / m

omit [DecidableEq ι] [Fintype ι] in
lemma avg_bound {F : Finset ι → ℝ} {L : ℝ}
    (hm : 0 < m) (total : ∑ b ∈ S, p b = m) (pos : ∀ b ∈ S, 0 ≤ p b)
    (bound : ∀ b ∈ S, |F b| ≤ L) : |mean S p m F| ≤ L := by
  rw [mean,abs_div,abs_of_pos hm, div_le_iff₀ hm, mul_comm L, ← total]
  exact bound_block pos bound

variable {X W : Finset ι → ι → ℝ}

def discrepancy (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (N : ℕ)
    (X W : Finset ι → ι → ℝ) (e : Finset ι) :=
  gammaChange S p s g N e (X e) - targetChange S p N e (W e)

/-- The weighted signed discrepancy, rather than its absolute first moment,
is the remaining input. This theorem assumes no determinant approximation. -/
theorem Regular.isolate (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e)) :
    |2 * mean S p N (fun e => drift S p s g z N e (X e)) +
      mean S p N (discrepancy S p s g N X W)| ≤ remainderConstant C K/(N:ℝ)^2 := by
  have H := avg_bound (m:=(N:ℝ)) (F:= fun e => 2 * drift S p s g z N e (X e) +
    discrepancy S p s g N X W e) (by linarith [A.size]) A.total
      (fun b hb => (A.weights b hb).1) (fun e he => (out e he).predictor)
  have eq (e) : p e * (2 * drift S p s g z N e (X e)) =
      2 * (p e * drift S p s g z N e (X e)) := by ring
  simp only [mean,mul_add,eq,sum_add_distrib,← mul_sum,add_div,mul_div_assoc] at H ⊢
  exact H

theorem Regular.mean_lower (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    {G : ℝ} (det : mean S p N (discrepancy S p s g N X W) ≤ G/(N:ℝ)^2) :
    -(remainderConstant C K + G) / (2*(N:ℝ)^2) ≤
      mean S p N (fun e => drift S p s g z N e (X e)) := by
  have H := (abs_le.mp (A.isolate out)).1
  rw [show -(remainderConstant C K + G) / (2*(N:ℝ)^2) =
    -(remainderConstant C K/(N:ℝ)^2 + G/(N:ℝ)^2)/2 by ring]
  linarith only [H,det]

theorem Regular.mean_abs (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    {G : ℝ} (det : |mean S p N (discrepancy S p s g N X W)| ≤ G/(N:ℝ)^2) :
    |mean S p N (fun e => drift S p s g z N e (X e))| ≤
      (remainderConstant C K + G) / (2*(N:ℝ)^2) := by
  have H := A.isolate out
  rw [abs_le] at H det ⊢
  rw [show (remainderConstant C K + G) / (2*(N:ℝ)^2) =
    (remainderConstant C K/(N:ℝ)^2 + G/(N:ℝ)^2)/2 by ring]
  constructor <;> linarith only [H,det]

/-- A stronger, pointwise determinant comparison implies the required signed estimate.
B can be any single family shared by all pivots. -/
theorem Regular.centeredComparison (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (B : Finset ι → ℝ) {G : ℝ}
    (det : ∀ e ∈ S, |discrepancy S p s g N X W e + centeredTerm S p B W e| ≤ G/(N:ℝ)^2) :
    |mean S p N (discrepancy S p s g N X W)| ≤ G/(N:ℝ)^2 := by
  have hc := A.centered sgn W (fun e he => (out e he).step.response) B
  have H := avg_bound (m:=(N:ℝ)) (F:=fun e => discrepancy S p s g N X W e +
      centeredTerm S p B W e) (by linarith [A.size]) A.total
        (fun b hb => (A.weights b hb).1) det
  simpa only [mean,mul_add,sum_add_distrib,hc,add_zero] using H

end QD
end
end PartDrift

-- InverseEntries.lean
section PartInverseEntries
/-! The inverse is the actual nonsingular inverse of the finite matrix.
We obtain the absolute row norm by testing against signs and then use
H * D = I to identify H - I = - H * (D - I). -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m C γ K ρ : ℝ}

def shiftedMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (shiftMap S p s g m)

@[simp] theorem shiftedMat_mulVec (x : ι → ℝ) :
    (shiftedMat S p s g m).mulVec x = shifted S p s g m x := by
  rw [shiftedMat,LinearMap.toMatrix'_mulVec,shiftMap_apply]

lemma shiftedMat_entry (A : Parent S p s g m ρ) (i j : ι) :
    shiftedMat S p s g m i j = (1 : Matrix ι ι ℝ) i j + offMatrix S p g m i j := by
  rw [shiftedMat,LinearMap.toMatrix'_apply,offForm A,Matrix.one_apply]
  simp [Pi.single_apply, mul_ite]

theorem shiftedMat_symm (A : Parent S p s g m ρ) :
    (shiftedMat S p s g m).transpose = shiftedMat S p s g m := by
  apply Matrix.ext
  intro i j
  have E : neighbour S p j i = neighbour S p i j := by
    simp only [neighbour,star,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : i ∈ b <;> by_cases k : j ∈ b <;> simp [h,k,mem_erase,ne_comm]
  rw [Matrix.transpose_apply,shiftedMat_entry A,shiftedMat_entry A]
  rw [offMatrix,offMatrix,E,mul_comm (g j),Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem Regular.inverseSymm (A : Regular S p s g m C γ) :
    ((shiftedMat S p s g m)⁻¹).transpose = (shiftedMat S p s g m)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,shiftedMat_symm A.toParent]

theorem Solver.detUnit (V : Solver S p s g m K) :
    IsUnit (shiftedMat S p s g m).det := by
  have hs : Function.Surjective (shiftedMat S p s g m).mulVec := by
    intro x
    exact ⟨V.V x,by rw [shiftedMat_mulVec,V.solve]⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)

theorem Solver.inverseApply (V : Solver S p s g m K) (y : ι → ℝ) :
    ((shiftedMat S p s g m)⁻¹).mulVec y = V.V y := by
  let D := shiftedMat S p s g m
  have h : D.mulVec (V.V y) = y := by rw [show D = shiftedMat S p s g m from rfl,
    shiftedMat_mulVec,V.solve]
  calc
    _ = D⁻¹.mulVec (D.mulVec (V.V y)) := congrArg D⁻¹.mulVec h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul D V.detUnit,Matrix.one_mulVec]

theorem Solver.inverseRow (V : Solver S p s g m K) (i : ι) :
    (∑ j, |(shiftedMat S p s g m)⁻¹ i j|) ≤ K := by
  let H := (shiftedMat S p s g m)⁻¹
  let y (j : ι) : ℝ := if 0 ≤ H i j then 1 else -1
  have bound (j : ι) : |y j - (0 : ι → ℝ) j| ≤ 1 := by
    unfold y
    split <;> simp
  have b := V.lip y 0 1 zero_le_one bound i
  rw [V.zero,Pi.zero_apply,sub_zero,mul_one,←V.inverseApply] at b
  calc
    _ = H.mulVec y i := by
      change _ = ∑ j, H i j * y j
      refine sum_congr rfl fun j _ => ?_
      change |H i j| = H i j * y j
      by_cases h : 0 ≤ H i j
      · simp [y,h,abs_of_nonneg h]
      · simp [y,h,abs_of_neg (not_le.mp h)]
    _ ≤ _ := (le_abs_self _).trans b

theorem Solver.inverseEntry (V : Solver S p s g m K) (A : Parent S p s g m ρ)
    (hρ : 0 ≤ ρ) (cap : ∀ i j, |offMatrix S p g m i j| ≤ 2*ρ) (i j : ι) :
    |(shiftedMat S p s g m)⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤ K*2*ρ := by
  let H := (shiftedMat S p s g m)⁻¹
  have hb : (∑ k, H i k * offMatrix S p g m k j) =
      (1 : Matrix ι ι ℝ) i j - H i j := by
    have h : (H * shiftedMat S p s g m) i j = (1 : Matrix ι ι ℝ) i j := by
      rw [show H = (shiftedMat S p s g m)⁻¹ from rfl,Matrix.nonsing_inv_mul _ V.detUnit]
    rw [Matrix.mul_apply] at h
    simp only [shiftedMat_entry A,mul_add,sum_add_distrib] at h
    have left : (∑ k, H i k * (1 : Matrix ι ι ℝ) k j) = H i j := by
      rw [←Matrix.mul_apply,Matrix.mul_one]
    rw [left] at h
    linarith only [h]
  change |H i j - (1 : Matrix ι ι ℝ) i j| ≤ _
  rw [abs_sub_comm,←hb]
  calc
    _ ≤ ∑ k, |H i k * offMatrix S p g m k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |H i k| * (2*ρ) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (cap k j) (abs_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (V.inverseRow i) (by positivity)

/-- Bounds for the inverse of the shifted parent Hessian.
    The same row bound applies to each column by symmetry. -/
theorem Regular.inverseBounds (A : Regular S p s g m C γ) :
    (∀ i j, |(shiftedMat S p s g m)⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤
      invConstant C γ * 2 * (C/m)) ∧
    (∀ i, (∑ j, |(shiftedMat S p s g m)⁻¹ i j|) ≤ invConstant C γ) ∧
    (∀ j, (∑ i, |(shiftedMat S p s g m)⁻¹ i j|) ≤ invConstant C γ) := by
  have hm : 0 < m := by linarith only [A.size]
  have hC : 0 < C := by linarith only [A.cap]
  have ht : 1/(2*m) ≤ C/m := by
    field_simp
    linarith only [A.cap]
  have cap := (offBounds A.toParent hm ht A.axesTotal A.axesBound).2.1
  obtain ⟨V⟩ := A.hasSolver
  refine ⟨V.inverseEntry A.toParent (by positivity) cap,V.inverseRow,?_⟩
  intro j
  have col (i : ι) : (shiftedMat S p s g m)⁻¹ i j = (shiftedMat S p s g m)⁻¹ j i := by
    exact congrArg (fun M : Matrix ι ι ℝ => M j i) A.inverseSymm
  simp only [col]
  exact V.inverseRow j

end QD
end
end PartInverseEntries

-- Perturb.lean
section PartPerturb
/-!
The actual off-diagonal change of the balanced Hessian on surviving labels.
The difference is extended by zero at removed labels. The gauge projector
is not part of this matrix.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D : ℝ}

def perturb (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (i j : ι) :=
  if i ∉ e ∧ j ∉ e then
    neighbour (kept S e) (update p h) i j - neighbour S p i j
  else 0

lemma neighbour_symm (S : Board ι) (p : Finset ι → ℝ) (i j : ι) :
    neighbour S p i j = neighbour S p j i := by
  unfold neighbour star
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases a : i ∈ b <;> by_cases c : j ∈ b <;>
    simp [a, c, mem_erase, ne_comm]

theorem perturb_symm (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i j : ι) : perturb S p e h i j = perturb S p e h j i := by
  rw [perturb, perturb, neighbour_symm _ _ i j, neighbour_symm S p i j]
  simp only [and_comm]

theorem perturb_diag (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i : ι) : perturb S p e h i i = 0 := by
  simp [perturb, neighbour]

variable [Fintype ι]

theorem perturb_entry (A : Parent S p s g m ρ)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (i j : ι) :
    |perturb S p e h i j| ≤ neighbour (lost S e) p i j + 8*r * neighbour S p i j := by
  have hr := (abs_nonneg _).trans (H.small i)
  have hn : 0 ≤ neighbour S p i j :=
    sum_nonneg fun b hb => ite_nonneg (A.weights b (mem_filter.mp hb).1).1 le_rfl
  have hl : 0 ≤ neighbour (lost S e) p i j :=
    sum_nonneg fun b hb =>
      ite_nonneg (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1 le_rfl
  unfold perturb
  split
  · have hs : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
      ext b
      simp [kept, star, and_left_comm, and_comm]
    have hk : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
      ext b
      simp [lost, star, and_left_comm, and_comm]
    unfold neighbour
    rw [hs, hk, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b hb
    have hb' := (mem_filter.mp hb).1
    have hp := (A.weights b hb').1
    by_cases hj : j ∈ b.erase i
    · by_cases hd : Disjoint b e
      · simp only [if_pos hj, if_pos hd, if_neg (not_not.mpr hd), zero_add]
        have ht := bound_along (A.lin.1 _ hb') H.small
        have h₁ := abs_exp_sub_one_le (show |along h b| ≤ 1 by linarith)
        rw [update, ← mul_sub_one, abs_mul, abs_of_nonneg hp, mul_comm (8*r)]
        exact mul_le_mul_of_nonneg_left (by linarith) hp
      · simp only [if_pos hj, if_neg hd, if_pos hd, zero_sub, abs_neg, abs_of_nonneg hp]
        exact le_add_of_nonneg_right (by positivity)
    · simp [hj]
  · rw [abs_zero]
    positivity

private lemma perturb_sum_majorant (A : Parent S p s g m ρ)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (i : ι) :
    ∑ j, |perturb S p e h i j| ≤ 3 * load (lost S e) p i + 24*r*load S p i := by
  have hL : ∑ j, neighbour (lost S e) p i j = 3 * load (lost S e) p i := by
    have h' := neighbourEval (lost S e) p i (fun _ => 1)
    simp only [mul_one] at h'
    rw [h', load, mul_sum]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_filter.mp hb
    simp [card_erase_of_mem hb'.2, A.lin.1 b (mem_filter.mp hb'.1).1, mul_comm]
  apply (sum_le_sum (s := univ) (fun j _ => perturb_entry A H small i j)).trans
  rw [sum_add_distrib, ← mul_sum, hL, neighbourRow A]
  exact le_of_eq (by ring)

/-- The maximum row sum, total entrywise one-norm and squared Frobenius
norm are controlled by cell mass. The number of unused labels is irrelevant. -/
theorem perturb_bounds (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) :
    (∀ i, ∑ j, |perturb S p e h i j| ≤ 12*ρ + 24*r) ∧
    (∑ i, ∑ j, |perturb S p e h i j| ≤ 48 + 96*m*r) ∧
    (∑ i, ∑ j, (perturb S p e h i j)^2 ≤ (12*ρ + 24*r)*(48 + 96*m*r)) := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hr := (abs_nonneg _).trans (H.small i₀)
  have row (i : ι) : ∑ j, |perturb S p e h i j| ≤ 12*ρ+24*r := by
    by_cases hi : i ∈ e
    · simp [perturb,hi]
      positivity
    · have hL := lost_load A.lin he hρ (fun b hb => (A.weights b hb).2) i hi
      have hR := mul_le_mul_of_nonneg_left (A.load_bounds i).2 hr
      linarith only [perturb_sum_majorant A H small i, hL, hR]
  have tot : ∑ i, ∑ j, |perturb S p e h i j| ≤ 48 + 96*m*r := by
    apply (sum_le_sum (s:=univ) (fun i _ => perturb_sum_majorant A H small i)).trans
    have hL := movement_incidence (p:=p) (S:=lost S e)
      (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hL, allLoads A]
    linarith only [A.loss he]
  refine ⟨row, tot, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left tot (show 0 ≤ 12*ρ+24*r by positivity))
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  have ent : |perturb S p e h i j| ≤ 12*ρ+24*r :=
    (single_le_sum (f:=fun t => |perturb S p e h i t|)
      (fun t _ => abs_nonneg _) (mem_univ j)).trans (row i)
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right ent (abs_nonneg _)

end QD
end
end PartPerturb

-- GaugeDelta.lean
section PartGaugeDelta
/-! The gauge correction on columns retained after deleting e. -/

noncomputable section
namespace QD
variable {ι : Type} [DecidableEq ι]

def gaugeDelta (g : ι → ℝ) (e : Finset ι) (m : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ e then 0 else g i * g j / (2*m*(m-1))

end QD
end
end PartGaugeDelta

-- ZEstimate.lean
section PartZEstimate
/-! Bounds for a perturbation with one term supported on four columns.
    A trace pairs these columns with four rows of the other factor,
    even when no corresponding column bounds are known for that factor. -/

noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cutCols (W : Matrix ι ι ℝ) (e : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ e then W i j else 0

private theorem cutRow (W : Matrix ι ι ℝ) (e : Finset ι) (i : ι) :
    (∑ j, |cutCols W e i j|) = ∑ j ∈ e, |W i j| := by
  simp only [cutCols, Matrix.of_apply, abs_ite, abs_zero, sum_ite_mem, univ_inter]

omit [DecidableEq ι] in
private theorem sumRow (A B : Matrix ι ι ℝ) (i : ι) :
    (∑ j, |(A+B) i j|) ≤ (∑ j, |A i j|) + (∑ j, |B i j|) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

omit [DecidableEq ι] in
private theorem sumTotal (A B : Matrix ι ι ℝ) :
    (∑ i, ∑ j, |(A+B) i j|) ≤ (∑ i, ∑ j, |A i j|) + (∑ i, ∑ j, |B i j|) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => sumRow A B i

omit [DecidableEq ι] in
private theorem productDiag (X W : Matrix ι ι ℝ) (i : ι) (v : ℝ)
    (hw : ∀ j, |W j i| ≤ v) :
    |(X * W) i i| ≤ (∑ j, |X i j|) * v := by
  rw [Matrix.mul_apply, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)

/-- No symmetry assumption on either factor. -/
theorem traceCut (X W : Matrix ι ι ℝ) (e : Finset ι) (r v : ℝ)
    (he : e.card = 4) (hx : ∀ i, ∑ j, |X i j| ≤ r) (hw : ∀ i j, |W i j| ≤ v) :
    |trace (X * cutCols W e)| ≤ 4*r*v := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by omega)
  have hv := (abs_nonneg _).trans (hw a a)
  have diag (i : ι) : (X * cutCols W e) i i = if i ∈ e then (X * W) i i else 0 := by
    by_cases hi : i ∈ e <;> simp [Matrix.mul_apply, cutCols, hi]
  have hid : trace (X * cutCols W e) = ∑ i ∈ e, (X * W) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, diag, sum_ite_mem, univ_inter]
  rw [hid]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul e (fun i => |(X * W) i i|) (r*v)
    fun i _ => (productDiag X W i v (fun j => hw j i)).trans
      (mul_le_mul_of_nonneg_right (hx i) hv)
  rw [nsmul_eq_mul, he, Nat.cast_ofNat, ← mul_assoc] at h
  exact h

omit [DecidableEq ι] in
private theorem traceGlobal (X G : Matrix ι ι ℝ) (L d : ℝ) (hd : 0 ≤ d)
    (htx : ∑ i, ∑ j, |X i j| ≤ L) (hg : ∀ i j, |G i j| ≤ d) :
    |trace (X*G)| ≤ L*d := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right htx hd)
  rw [sum_mul]
  exact sum_le_sum fun i _ => productDiag X G i d (fun j => hg j i)

omit [DecidableEq ι] in
private theorem traceAdd (A B : Matrix ι ι ℝ) :
    trace ((A+B)*(A+B)) = trace (A*A) + 2*trace (A*B) + trace (B*B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
  ring

theorem zEstimate (X W G : Matrix ι ι ℝ) (e : Finset ι) (r v u L K M d : ℝ)
    (he : e.card = 4)
    (hx : ∀ i, ∑ j, |X i j| ≤ r) (htx : ∑ i, ∑ j, |X i j| ≤ L)
    (hw : ∀ i j, |W i j| ≤ v) (hc : ∀ j, ∑ i, |W i j| ≤ K+1)
    (hg : ∀ i, ∑ j, |G i j| ≤ u) (htg : ∑ i, ∑ j, |G i j| ≤ M)
    (hd : ∀ i j, |G i j| ≤ d) :
    (∀ i, ∑ j, |(X+cutCols W e+G) i j| ≤ r+4*v+u) ∧
    (∑ i, ∑ j, |(X+cutCols W e+G) i j| ≤ L+4*(K+1)+M) ∧
    |trace ((X+cutCols W e+G)*(X+cutCols W e+G)) - trace (X*X)| ≤
      8*r*v + 16*v^2 + d*(2*(L+4*(K+1))+M) := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by omega)
  have hd0 := (abs_nonneg _).trans (hd a a)
  let Y := cutCols W e
  have hy (i : ι) : ∑ j, |Y i j| ≤ 4*v := by
    rw [cutRow]
    have h := sum_le_card_nsmul e (fun j => |W i j|) v (fun j _ => hw i j)
    rwa [nsmul_eq_mul, he, Nat.cast_ofNat] at h
  have hty : ∑ i, ∑ j, |Y i j| ≤ 4*(K+1) := by
    simp only [Y,cutRow]
    rw [sum_comm]
    have h := sum_le_card_nsmul e (fun j => ∑ i, |W i j|) (K+1) (fun j _ => hc j)
    rwa [nsmul_eq_mul, he, Nat.cast_ofNat] at h
  have ht := (sumTotal X Y).trans (add_le_add htx hty)
  refine ⟨fun i => (sumRow (X+Y) G i).trans (add_le_add
    ((sumRow X Y i).trans (add_le_add (hx i) (hy i))) (hg i)),
    (sumTotal (X+Y) G).trans (add_le_add ht htg), ?_⟩
  have hxy : |trace (X*Y)| ≤ 4*r*v := traceCut X W e r v he hx hw
  have hyy : |trace (Y*Y)| ≤ 4*(4*v)*v := traceCut Y W e (4*v) v he hy hw
  have hcg := traceGlobal (X+Y) G (L+4*(K+1)) d hd0 ht hd
  have hgg := traceGlobal G G M d hd0 htg hd
  change |trace ((X+Y+G)*(X+Y+G))-trace (X*X)| ≤ _
  rw [traceAdd, traceAdd X Y]
  rw [abs_le] at hxy hyy hcg hgg ⊢
  constructor <;> linarith only [hxy,hyy,hcg,hgg]
end QD
end
end PartZEstimate

-- ZBounds.lean
section PartZBounds
/-! The finite perturbation Z obtained using the actual parent inverse.
    Its absolute row and total mass bounds do not count inactive labels. -/

noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {e : Finset ι}
    {s g h w : ι → ℝ} {m C γ r D : ℝ}

def xMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) : Matrix ι ι ℝ :=
  (shiftedMat S p s g m)⁻¹ * Matrix.of (perturb S p e h)

def zMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) : Matrix ι ι ℝ :=
  xMat S p s g m e h + cutCols ((shiftedMat S p s g m)⁻¹-1) e + gaugeDelta g e m

theorem Regular.gaugeEstimates (A : Regular S p s g m C γ) (e : Finset ι) (hm : 2 ≤ m) :
    (∀ i, ∑ j, |gaugeDelta g e m i j| ≤ 2/m) ∧
    (∑ i, ∑ j, |gaugeDelta g e m i j| ≤ 4) ∧
    (∀ i j, |gaugeDelta g e m i j| ≤ 1/m^2) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have he (i j : ι) : |gaugeDelta g e m i j| ≤ |g i| * |g j| / m^2 := by
    unfold gaugeDelta
    rw [Matrix.of_apply]
    split
    · rw [abs_zero]
      positivity
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2*m*(m-1)), abs_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hr (i : ι) : (∑ j, |gaugeDelta g e m i j|) ≤ |g i| * (2/m) := by
    refine (sum_le_sum (s:=univ) (fun j _ => he i j)).trans (le_of_eq ?_)
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, A.axesTotal]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hr i).trans (mul_le_of_le_one_left (by positivity) (A.axesBound i))
  · refine (sum_le_sum (s:=univ) (fun i _ => hr i)).trans (le_of_eq ?_)
    rw [← sum_mul, A.axesTotal]
    field_simp
    ring
  · intro i j
    refine (he i j).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul (A.axesBound i) (A.axesBound j) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)

private theorem traceColumns (W : Matrix ι ι ℝ) (e : Finset ι) :
    trace (cutCols W e) = ∑ i ∈ e, W i i := by
  simp only [Matrix.trace, Matrix.diag_apply, cutCols, Matrix.of_apply, sum_ite_mem, univ_inter]

theorem Regular.gaugeTrace (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) : trace (gaugeDelta g e m) = 1/m := by
  have hm : 0 < m := by linarith only [A.size]
  have hm' : 0 < m-1 := by linarith only [A.size]
  have hdiag (i : ι) : gaugeDelta g e m i i = |trim g e i| / (2*m*(m-1)) := by
    by_cases hi : i ∈ e
    · simp [gaugeDelta,trim,hi]
    · have hsq : g i * g i = |g i| := by
        rcases sgn i with hz|ho
        · simp [hz]
        · rw [← sq, ← sq_abs, ho, one_pow]
      simp only [gaugeDelta, Matrix.of_apply, trim, if_neg hi, hsq]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, div_eq_mul_inv, ← sum_mul,
    A.residualAxes he]
  field_simp

theorem Regular.zTrace (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (h : ι → ℝ) :
    trace (zMat S p s g m e h) = trace (xMat S p s g m e h) +
      (∑ i ∈ e, ((shiftedMat S p s g m)⁻¹ - 1) i i) + 1/m := by
  rw [zMat, trace_add, trace_add, traceColumns, A.gaugeTrace he sgn]

omit [DecidableEq ι] in
private theorem productRow (H P : Matrix ι ι ℝ) (i : ι) :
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

private theorem subtractOne (H : Matrix ι ι ℝ) (K : ℝ) (h : ∀ j, ∑ i, |H i j| ≤ K)
    (j : ι) : ∑ i, |(H-1) i j| ≤ K+1 := by
  calc
    _ ≤ ∑ i, (|H i j| + |(1 : Matrix ι ι ℝ) i j|) := by
      apply sum_le_sum
      intro i _
      rw [Matrix.sub_apply]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add (h j) (le_of_eq ?_)
      simp [Matrix.one_apply,abs_ite]

theorem Regular.zBounds (A : Regular S p s g m C γ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (hm : 2 ≤ m) :
    let K := invConstant C γ
    let rx := K*(12*(C/m)+24*r)
    let Lx := K*(48+96*m*r)
    let v := K*2*(C/m)
    let Z := zMat S p s g m e h
    let X := xMat S p s g m e h
    (∀ i, ∑ j, |Z i j| ≤ rx+4*v+2/m) ∧
    (∑ i, ∑ j, |Z i j| ≤ Lx+4*(K+1)+4) ∧
    |trace (Z*Z)-trace (X*X)| ≤ 8*rx*v + 16*v^2 + (1/m^2)*(2*(Lx+4*(K+1))+4) := by
  obtain ⟨entry,hrow,hcol⟩ := A.inverseBounds
  obtain ⟨row,tot,_⟩ := perturb_bounds A.toParent he H small
  obtain ⟨gRow,gTot,gEntry⟩ := A.gaugeEstimates e hm
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hk : 0 ≤ invConstant C γ :=
    (sum_nonneg fun _ _ => abs_nonneg _).trans (hrow a)
  have hb : 0 ≤ 12*(C/m)+24*r := (sum_nonneg fun _ _ => abs_nonneg _).trans (row a)
  obtain ⟨rx,lx⟩ := productBounds (shiftedMat S p s g m)⁻¹ (Matrix.of (perturb S p e h))
    (invConstant C γ) (12*(C/m)+24*r) (48+96*m*r) hk hb hrow hcol row tot
  exact zEstimate (xMat S p s g m e h) ((shiftedMat S p s g m)⁻¹-1)
    (gaugeDelta g e m) e _ _ _ _ _ _ _ (A.lin.1 _ he) rx lx entry
    (subtractOne _ _ hcol) gRow gTot gEntry

end QD
end
end PartZBounds

-- Ratio.lean
section PartRatio
/-! Exact finite determinant reduction. Deleted coordinates remain in the
ambient type with unit diagonal. A single column restriction before
Sylvester's identity accounts for all interactions with the deleted block.
No inverse, spectral gap, or determinant sign is assumed for the child. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m C γ : ℝ}

theorem Regular.gaugeEigen (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) :
    (shiftedMat S p s g m).mulVec g = g := by
  have hm : 0 < m := by linarith only [A.size]
  have gg : (∑ j, g j * g j) = 2*m := by
    refine Eq.trans ?_ A.axesTotal
    apply sum_congr rfl
    intro j _
    rw [←sq,←sq_abs]
    rcases sgn j with h|h <;> simp [h]
  rw [shiftedMat_mulVec]
  funext i
  have z : (∑ b ∈ star S i, p b * along g b) = 0 := by
    apply sum_eq_zero
    intro b hb
    rw [A.axes b (mem_filter.mp hb).1,mul_zero]
  rw [shifted,action,A.gauge,z,gg,div_self (by positivity : 2*m ≠ 0)]
  ring

theorem Regular.gaugeMul (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) :
    shiftedMat S p s g m * gaugeDelta g e m = gaugeDelta g e m := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ e
  · simp [gaugeDelta,hj]
  have eigen : (∑ k, shiftedMat S p s g m i k * g k) = g i :=
    congrFun (A.gaugeEigen sgn) i
  simp only [gaugeDelta,Matrix.of_apply,if_neg hj,div_eq_mul_inv,←mul_assoc,
    ←sum_mul,eigen]

/-- Entry decomposition using the balance equations alone. -/
lemma balance.matrixEntry (bal : balance S p s) (g : ι → ℝ) (m : ℝ) (i j : ι) :
    shiftedMat S p s g m i j = (1 : Matrix ι ι ℝ) i j + offMatrix S p g m i j := by
  have split : (∑ b ∈ star S i, p b * along (Pi.single j (1:ℝ)) b) =
      load S p i * (if i=j then 1 else 0) + neighbour S p i j := by
    rw [load,sum_mul,neighbour,←sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [along,←add_sum_erase b _ (mem_filter.mp hb).2]
    simp [Pi.single_apply,mul_add,mul_ite]
  rw [shiftedMat,LinearMap.toMatrix'_apply,shiftMap_apply,shifted,action,split]
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true,Matrix.one_apply,offMatrix]
  by_cases hij : i=j
  · simp only [if_pos hij]
    rw [←mul_div_assoc]
    linarith only [bal i]
  · simp only [if_neg hij,zero_add]
    ring

private lemma mulCut (D V : Matrix ι ι ℝ) (e : Finset ι) :
    D * cutCols V e = cutCols (D*V) e := by
  apply Matrix.ext
  intro i j
  by_cases hj : j ∈ e <;> simp [cutCols,Matrix.mul_apply,hj]

private def padded (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) :=
  shiftedMat S p s g m * (1 + zMat S p s g m e h) - 1

private lemma paddedEntry (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) (h : ι → ℝ) (i j : ι) :
    padded S p s g m e h i j =
      if j ∈ e then 0 else
        offMatrix S p g m i j + perturb S p e h i j + gaugeDelta g e m i j := by
  obtain ⟨V⟩ := A.hasSolver
  have inv := Matrix.mul_nonsing_inv _ V.detUnit
  rw [padded,zMat,xMat,Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,Matrix.mul_add,
    ←Matrix.mul_assoc,inv,Matrix.one_mul,mulCut,Matrix.mul_sub,inv,Matrix.mul_one,
    A.gaugeMul sgn]
  simp only [Matrix.sub_apply,Matrix.add_apply,cutCols,Matrix.of_apply]
  by_cases hj : j ∈ e
  · simp only [hj,if_true,gaugeDelta,Matrix.of_apply,perturb,not_true_eq_false,
      and_false,if_false]
    ring
  · rw [if_neg hj,if_neg hj,shiftedMat_entry A.toParent]
    ring

private def keepMask (e : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => if i ∈ e then 0 else 1)

omit [Fintype ι] in
private lemma lostNeighbour (S : Board ι) (q : Finset ι → ℝ)
    (e : Finset ι) (i j : ι) (hi : i ∈ e) : neighbour (kept S e) q i j = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  exact False.elim (disjoint_left.mp (mem_filter.mp hb').2 hib hi)

private lemma childOff (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) (h : ι → ℝ) (i j : ι) :
    offMatrix (kept S e) (update p h) (trim g e) (m-1) i j =
      (keepMask e * padded S p s g m e h) i j := by
  rw [keepMask,Matrix.diagonal_mul,paddedEntry A sgn]
  by_cases hi : i ∈ e
  · rw [if_pos hi,zero_mul,offMatrix,lostNeighbour _ _ _ _ _ hi]
    simp [trim,hi]
  rw [if_neg hi,one_mul]
  by_cases hj : j ∈ e
  · rw [if_pos hj,offMatrix,neighbour_symm,lostNeighbour _ _ _ _ _ hj]
    simp [trim,hj]
  have hm : 0 < m := by linarith only [A.size]
  have hm1 : 0 < m-1 := by linarith only [A.size]
  simp only [offMatrix,trim,perturb,hi,hj,if_neg,not_false_eq_true,
    and_self,if_true,gaugeDelta,Matrix.of_apply]
  field_simp
  ring

/-- Exact determinant comparison. No asymptotic approximation is used.
The ambient matrix includes every removed coordinate as an identity block.
The scalar correction in gaugeDelta is defined at parent size m. -/
theorem Regular.detRatio (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (bal : balance (kept S e) (update p h) (nextSlack s e h)) :
    gammaDet (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1) =
      gammaDet S p s g m * (1 + zMat S p s g m e h).det := by
  let F := padded S p s g m e h
  have right : F * keepMask e = F := by
    apply Matrix.ext
    intro i j
    rw [keepMask,Matrix.mul_diagonal]
    by_cases hj : j ∈ e
    · simp [F,paddedEntry A sgn,hj]
    · simp [hj]
  have child : shiftedMat (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1) =
      1 + keepMask e * F := by
    apply Matrix.ext
    intro i j
    rw [bal.matrixEntry,childOff A sgn,Matrix.add_apply]
  have parent : 1 + F = shiftedMat S p s g m * (1 + zMat S p s g m e h) := by
    unfold F padded
    rw [add_comm,sub_add_cancel]
  change (shiftedMat (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1)).det =
    (shiftedMat S p s g m).det * (1 + zMat S p s g m e h).det
  rw [child,Matrix.det_one_add_mul_comm,right,parent,Matrix.det_mul]

end QD
end
end PartRatio

-- Jacobi.lean
section PartJacobi
/-! Jacobi's log determinant derivative along a real affine line.
    Only the matrix at the differentiation point must be invertible. -/

namespace QD
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem detAtZero (Y : Matrix ι ι ℝ) :
    HasDerivAt (fun x : ℝ => Matrix.det (1 + x • Y)) (Matrix.trace Y) 0 := by
  let p := det (1 + (X : ℝ[X]) • Y.map C)
  have he (x : ℝ) : p.eval x = det (1 + x • Y) := by
    simp [p, eval_det, ← Matrix.smul_eq_mul_diagonal]
  have hp := p.hasDerivAt 0
  have hd : p.derivative.eval 0 = trace Y := Matrix.derivative_det_one_add_X_smul Y
  simpa only [he, hd] using hp

theorem jacobiAffine (A Z : Matrix ι ι ℝ) (t : ℝ) (h : IsUnit (A + t • Z)) :
    HasDerivAt (fun x : ℝ => Real.log (Matrix.det (A + x • Z)))
      (Matrix.trace ((A + t • Z)⁻¹ * Z)) t := by
  let M := A + t • Z
  let Y := M⁻¹ * Z
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
  have he (x : ℝ) : M.det * det (1 + (x-t) • Y) = det (A + x • Z) := by
    rw [← det_mul, mul_add, mul_one, Matrix.mul_smul, show M * Y = Z from
        Matrix.mul_nonsing_inv_cancel_left M Z hu, sub_smul]
    unfold M
    rw [add_assoc, add_comm (t • Z), sub_add_cancel]
  have h₀ := (detAtZero Y).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hp : HasDerivAt (fun x : ℝ => det (A + x • Z)) (M.det * trace Y) t := by
    simpa only [Function.comp_apply, mul_one, he] using h₀.const_mul M.det
  have hlog := hp.log hu.ne_zero
  change HasDerivAt _ (M.det * trace Y / M.det) t at hlog
  rw [mul_div_cancel_left₀ _ hu.ne_zero] at hlog
  exact hlog

theorem jacobi (Z : Matrix ι ι ℝ) (t : ℝ) (h : IsUnit (1 + t • Z)) :
    HasDerivAt (fun x : ℝ => Real.log (Matrix.det (1 + x • Z)))
      (Matrix.trace ((1 + t • Z)⁻¹ * Z)) t :=
  jacobiAffine 1 Z t h

end QD
end PartJacobi

-- Resolvent.lean
section PartResolvent
/-!
Dimension-free derivative estimate for log det(I+tZ).
No diagonalization is required. The maximum absolute row sum controls
the inverse on the whole segment. Total entry mass supplies the trace bound.
-/

noncomputable section
namespace QD
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem resolvent_product (Z : Matrix ι ι ℝ) {r d : ℝ}
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (hd : 0 ≤ d)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ d) (i : ι) :
    |(Z *ᵥ x) i| ≤ r * d := by
  unfold mulVec dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (row i) hd)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- Applied to d=0 this proves injectivity, and to d=1 the entry bound. -/
theorem resolvent_control (Z : Matrix ι ι ℝ) {r t d : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : ι → ℝ) (hx : ∀ i, |((1 + t • Z) *ᵥ x) i| ≤ d) (i : ι) :
    |x i| ≤ 2*d := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |x j|) ⟨i,mem_univ i⟩
  have hz := resolvent_product Z row (abs_nonneg (x k)) x (fun j => hk j (mem_univ j)) k
  have hb : |t * (Z *ᵥ x) k| ≤ (1/2) * |x k| := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans
      (hz.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
  have he : x k = ((1 + t • Z) *ᵥ x) k + -(t * (Z *ᵥ x) k) := by
    rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ha := abs_add_le (((1 + t • Z) *ᵥ x) k) (-(t * (Z *ᵥ x) k))
  rw [← he, abs_neg] at ha
  exact (hk i (mem_univ i)).trans (by linarith only [ha,hb,hx k])

theorem resolvent_unit (Z : Matrix ι ι ℝ) {r t : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsUnit (1 + t • Z) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have hh : (1 + t • Z) *ᵥ (x-y) = 0 := by rw [mulVec_sub, he, sub_self]
  funext i
  have hi := resolvent_control Z hs row ht ht' (d:=0) (x-y) (by simp [hh]) i
  simpa [sub_eq_zero] using hi

theorem resolvent_entry (Z : Matrix ι ι ℝ) {r t : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (i j : ι) :
    |(1 + t • Z)⁻¹ i j| ≤ 2 := by
  let A := 1 + t • Z
  have hA := (isUnit_iff_isUnit_det A).mp (resolvent_unit Z hs row ht ht')
  have hx (k : ι) : |(A *ᵥ (fun l => A⁻¹ l j)) k| ≤ 1 := by
    change |(A * A⁻¹) k j| ≤ 1
    rw [mul_nonsing_inv A hA, Matrix.one_apply]
    split <;> norm_num
  simpa only [mul_one] using resolvent_control Z hs row ht ht' _ hx i

/-- Exact quadratic resolvent identity under the trace. -/
theorem resolvent_identity (Z : Matrix ι ι ℝ) (t : ℝ) (un : IsUnit (1 + t • Z)) :
    trace ((1 + t • Z)⁻¹ * Z) - trace Z + t * trace (Z * Z) =
      t^2 * trace (Z * (Z * (Z * (1 + t • Z)⁻¹))) := by
  let A := 1 + t • Z
  have inv : A⁻¹ * (1 + t • Z) = 1 :=
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp un)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at inv
  have h₁ := congrArg (fun M : Matrix ι ι ℝ => M * Z) inv
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h₁
  have h₂ := congrArg (fun M : Matrix ι ι ℝ => M * Z) h₁
  rw [Matrix.add_mul, Matrix.smul_mul] at h₂
  have hs := congrArg Matrix.trace h₁
  have ht := congrArg Matrix.trace h₂
  rw [trace_add, trace_smul, smul_eq_mul] at hs ht
  have hcyc : trace (A⁻¹ * Z * Z * Z) = trace (Z * (Z * (Z * A⁻¹))) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hcyc] at ht
  change trace (A⁻¹ * Z) - trace Z + t * trace (Z * Z) =
      t^2 * trace (Z * (Z * (Z * A⁻¹)))
  linarith only [hs,congrArg (fun y : ℝ => t*y) ht]

omit [DecidableEq ι] in
private theorem resolvent_trace_product (Z W : Matrix ι ι ℝ) {L d : ℝ}
    (total : ∑ i, ∑ j, |Z i j| ≤ L) (hd : 0 ≤ d)
    (bound : ∀ i j, |W i j| ≤ d) :
    |trace (Z * W)| ≤ L*d := by
  unfold Matrix.trace
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right total hd)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound j i) (abs_nonneg _)

theorem resolvent (Z : Matrix ι ι ℝ) {r L t : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (total : ∑ i, ∑ j, |Z i j| ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsUnit (1 + t • Z) ∧
      |trace ((1 + t • Z)⁻¹ * Z) - trace Z + t * trace (Z * Z)| ≤ 2*L*r^2 := by
  have un := resolvent_unit Z hs row ht ht'
  refine ⟨un, ?_⟩
  let A := 1 + t • Z
  have h₁ (i j : ι) : |(Z * A⁻¹) i j| ≤ r * 2 :=
    resolvent_product Z row (by norm_num : (0:ℝ) ≤ 2) (fun k => A⁻¹ k j)
      (fun k => resolvent_entry Z hs row ht ht' k j) i
  have h₂ (i j : ι) : |(Z * (Z * A⁻¹)) i j| ≤ r * (r*2) :=
    resolvent_product Z row (by positivity : 0 ≤ r*2) (fun k => (Z * A⁻¹) k j)
      (fun k => h₁ k j) i
  have h₃ := resolvent_trace_product Z _ total (by positivity : 0 ≤ r * (r*2)) h₂
  rw [resolvent_identity Z t un, abs_mul, abs_sq]
  have ht2 : t^2 ≤ 1 := by nlinarith
  exact (mul_le_of_le_one_left (abs_nonneg _) ht2).trans
    (h₃.trans_eq (by ring))
end QD
end
end PartResolvent

-- LogDet.lean
section PartLogDet
/-! Quadratic log determinant expansion without a factor for the ambient dimension. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem logDetError (Z : Matrix ι ι ℝ) {r L : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (total : ∑ i, ∑ j, |Z i j| ≤ L) :
    (1+Z).det ≠ 0 ∧
    |Real.log (1+Z).det - trace Z + trace (Z*Z)/2| ≤ 2*L*r^2 := by
  have H {t : ℝ} := resolvent Z (t:=t) hr hs row total
  have hu : IsUnit (1 + Z) := by
    simpa using (H (t:=1) zero_le_one le_rfl).1
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero,?_⟩
  let f (t : ℝ) := Real.log (1+t • Z).det - t*trace Z + t^2/2*trace (Z*Z)
  let d (t : ℝ) := trace ((1+t • Z)⁻¹*Z) - trace Z + t*trace (Z*Z)
  have diff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (d t) t := by
    have I := hasDerivAt_id' t
    have J := jacobi Z t (H ht.1 ht.2).1
    have D := (J.sub (I.mul_const (trace Z))).add
      (((I.pow 2).div_const 2).mul_const (trace (Z*Z)))
    convert! D using 1
    unfold d
    push_cast
    ring
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d (show (0:ℝ)<1 by norm_num)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have b : |d t| ≤ 2*L*r^2 := (H ht.1.le ht.2.le).2
  rw [h] at b
  simp [f] at b
  convert b using 2
  ring
end QD
end
end PartLogDet

-- PerturbLead.lean
section PartPerturbLead
/-! Quadratic perturbation trace. Distinct cells cannot contribute to the
same off-diagonal entry. Pivot, single hit and survivor counts are exact. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D : ℝ}

private def deltaCell (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (b : Finset ι) :=
  (if Disjoint b e then update p h b else 0) - p b

private def piece (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (b : Finset ι) (i j : ι) :=
  if i ∈ b \ e then
    (if j ∈ (b \ e).erase i then deltaCell p e h b else 0)
  else 0

private lemma piece_sum (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i j : ι) : perturb S p e h i j = ∑ b ∈ S, piece p e h b i j := by
  by_cases live : i ∉ e ∧ j ∉ e
  · rw [perturb, if_pos live, neighbour, neighbour, star, star, kept,
      sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    simp only [piece, mem_sdiff, live.1, live.2, not_false_eq_true, and_true, mem_erase, deltaCell]
    split_ifs <;> first | rfl | ring
  · rw [perturb, if_neg live]
    symm
    refine sum_eq_zero fun b _ => ?_
    unfold piece
    split
    · rename_i h₁
      rw [if_neg]
      intro h₂
      exact live ⟨(mem_sdiff.mp h₁).2, (mem_sdiff.mp (mem_erase.mp h₂).2).2⟩
    · rfl

private lemma piece_sq (lin : LinearBoard S) (p : Finset ι → ℝ) (e : Finset ι)
    (h : ι → ℝ) (i j : ι) :
    (perturb S p e h i j)^2 = ∑ b ∈ S, (piece p e h b i j)^2 := by
  rw [piece_sum]
  by_cases H : ∃ b ∈ S, piece p e h b i j ≠ 0
  · obtain ⟨b,hb,hb'⟩ := H
    have mem (a : Finset ι) (ha : piece p e h a i j ≠ 0) : i ∈ a ∧ j ∈ a ∧ j ≠ i := by
      unfold piece at ha
      split at ha
      · rename_i h₁
        split at ha
        · rename_i h₂
          exact ⟨(mem_sdiff.mp h₁).1, (mem_sdiff.mp (mem_erase.mp h₂).2).1,
            (mem_erase.mp h₂).1⟩
        · contradiction
      · contradiction
    have zero (a : Finset ι) (ha : a ∈ S) (hne : a ≠ b) : piece p e h a i j = 0 := by
      by_contra hn
      obtain ⟨hai,haj,hji⟩ := mem a hn
      obtain ⟨hbi,hbj,_⟩ := mem b hb'
      exact hji (card_le_one.mp (lin.2 a ha b hb hne) j (mem_inter.mpr ⟨haj,hbj⟩)
        i (mem_inter.mpr ⟨hai,hbi⟩))
    rw [sum_eq_single_of_mem b hb zero]
    symm
    exact sum_eq_single_of_mem b hb fun a ha hne => by rw [zero a ha hne]; norm_num
  · push Not at H
    rw [sum_eq_zero H, sum_eq_zero (fun b hb => by rw [H b hb]; norm_num)]
    norm_num

variable [Fintype ι]

private lemma piece_total (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (b : Finset ι) :
    ∑ i, ∑ j, (piece p e h b i j)^2 =
      ((b \ e).card : ℝ) * (((b \ e).card - 1 : ℕ) : ℝ) * (deltaCell p e h b)^2 := by
  have H (i : ι) : ∑ j, (piece p e h b i j)^2 =
      if i ∈ b \ e then (((b \ e).card - 1 : ℕ) : ℝ) * (deltaCell p e h b)^2 else 0 := by
    by_cases hi : i ∈ b \ e
    · simp only [piece, if_pos hi, ite_pow, zero_pow (by decide : 2 ≠ 0),
        sum_ite_mem, univ_inter, sum_const, card_erase_of_mem hi, nsmul_eq_mul]
    · simp [piece,hi]
  simp only [H, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_assoc]

theorem perturb_exact (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (h : ι → ℝ) :
    (∑ i, ∑ j, (perturb S p e h i j)^2)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ)) =
    (∑ b ∈ kept S e, 12*(update p h b - p b)^2) - 24*(p e)^2 := by
  have heq : (∑ i, ∑ j, (perturb S p e h i j)^2) =
      ∑ b ∈ S, ∑ i, ∑ j, (piece p e h b i j)^2 := by
    simp_rw [piece_sq lin]
    rw [sum_comm (s:=S) (t:=univ)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [heq, ← sum_sub_distrib, kept, sum_filter,
    show 24*(p e)^2 = ∑ b ∈ S, if b=e then 24*(p e)^2 else 0 by rw [sum_ite_eq', if_pos he],
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  rw [piece_total]
  have hc := card_sdiff_add_card_inter b e
  rw [lin.1 b hb] at hc
  by_cases hbe : b = e
  · subst b
    have nd : ¬ Disjoint e e := by
      intro hd
      have hh := disjoint_iff_inter_eq_empty.mp hd
      rw [inter_self] at hh
      have h₄ := lin.1 e he
      simp [hh] at h₄
    rw [if_neg nd]
    simp [lin.1 e he]
    ring
  · rw [if_neg hbe]
    by_cases hd : Disjoint b e
    · have h₀ : (b ∩ e).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]
      rw [show (b \ e).card = 4 by omega, h₀, if_pos hd, deltaCell, if_pos hd]
      norm_num
    · have h₁ := meet_one lin he hb hbe hd
      rw [show (b \ e).card = 3 by omega, h₁, if_neg hd, deltaCell, if_neg hd]
      norm_num

theorem perturb_lead (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) :
    |(∑ i, ∑ j, (perturb S p e h i j)^2)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ))|
      ≤ 768*m*ρ*r^2 + 24*ρ^2 := by
  rw [perturb_exact A.lin he, sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have h₀ : ∑ b ∈ kept S e, p b ≤ m := by
      rw [← A.total]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => (A.weights b hb).1)
    have hρ := (A.weights e he).1.trans (A.weights e he).2
    have hu : ∑ b ∈ kept S e, 12*(update p h b - p b)^2 ≤
        ∑ b ∈ kept S e, p b * (768 * ρ * r^2) := by
      refine sum_le_sum fun b hb => ?_
      have hb' := (mem_filter.mp hb).1
      obtain ⟨hp0,hpρ⟩ := A.weights b hb'
      have ht := bound_along (A.lin.1 _ hb') H.small
      have h₁ := abs_exp_sub_one_le (show |along h b| ≤ 1 by linarith)
      have hd : |update p h b - p b| ≤ p b * (8*r) := by
        rw [update, ← mul_sub_one, abs_mul, abs_of_nonneg hp0]
        exact mul_le_mul_of_nonneg_left (by linarith) hp0
      have hq := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpρ hp0) (sq_nonneg r)
      linarith only [hq,hp]
    rw [← sum_mul] at hu
    rw [abs_of_nonneg (sum_nonneg fun b _ => by positivity)]
    apply hu.trans
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 768 * ρ * r^2 by positivity)]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (A.weights e he).1 (A.weights e he).2 2) (by norm_num)
end QD
end
end PartPerturbLead

-- TraceReplace.lean
section PartTraceReplace
/-! Quadratic trace after multiplying the perturbation by I + W.
This is the replacement estimate of C2, §D, conditional on the entry
bound for W. The identity matrix is absorbed into the first summand. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [Fintype ι]

def corrected (A W : ι → ι → ℝ) (i j : ι) :=
  A i j + ∑ k, W i k * A k j

theorem trace_replace (A W : ι → ι → ℝ) {v L ℓ : ℝ} (hv : 0 ≤ v) (hℓ : 0 ≤ ℓ)
    (sym : ∀ i j, A i j = A j i)
    (small : ∀ i j, |W i j| ≤ v)
    (row : ∀ i, ∑ j, |A i j| ≤ ℓ)
    (total : ∑ i, ∑ j, |A i j| ≤ L) :
    |(∑ i, ∑ j, corrected A W i j * corrected A W j i) -
      (∑ i, ∑ j, (A i j)^2)| ≤ 2*v*L*ℓ + v^2*L^2 := by
  let R (i : ι) := ∑ j, |A i j|
  let B (i j : ι) := ∑ k, W i k * A k j
  have hn (i) : 0 ≤ R i := sum_nonneg (fun _ _ => abs_nonneg _)
  have he (i j : ι) : |B i j| ≤ v * R j := by
    unfold B R
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, sym k j]
    exact mul_le_mul_of_nonneg_right (small i k) (abs_nonneg _)
  have h₁ (i j : ι) : |B i j| ≤ v*ℓ :=
    (he i j).trans (mul_le_mul_of_nonneg_left (row j) hv)
  have h₂ (i j : ι) :
      |corrected A W i j * corrected A W j i - (A i j)^2| ≤
        (2*v*ℓ)*|A i j| + v^2*R i*R j := by
    have hid : corrected A W i j * corrected A W j i - (A i j)^2 =
        (B i j + B j i) * A i j + B i j * B j i := by
      change (A i j + B i j) * (A j i + B j i) - (A i j)^2 = _
      rw [sym j i]
      ring
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ?_
    · apply (abs_add_le _ _).trans
      linarith only [h₁ i j,h₁ j i]
    · apply (mul_le_mul (he i j) (he j i) (abs_nonneg _) (mul_nonneg hv (hn j))).trans
      exact le_of_eq (by ring)
  have ht : ∑ i, R i ≤ L := total
  have hs : ∑ i, ∑ j, ((2*v*ℓ)*|A i j| + v^2*R i*R j) =
       (2*v*ℓ)*(∑ i, R i) + v^2*(∑ i, R i)^2 := by
    rw [sq (∑ i, R i), ← mul_assoc (v^2), mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h : v^2 * R i * ∑ j, R j = (v^2 * ∑ j, R j) * R i := by ring
    exact congrArg (fun y => (2*v*ℓ)*R i + y) h
  have hR : 0 ≤ ∑ i, R i := sum_nonneg fun i _ => hn i
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ i, ∑ j, ((2*v*ℓ)*|A i j| + v^2*R i*R j))
      ≤ 2*v*L*ℓ + v^2*L^2 from ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h₂ i j)
  · rw [hs]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*v*ℓ)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR ht 2) (sq_nonneg v))
variable [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D v : ℝ}

/-- The complete quadratic trace estimate under an entrywise inverse bound. -/
theorem corrected_lead (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8)
    (W : ι → ι → ℝ) (hv : 0 ≤ v) (hw : ∀ i j, |W i j| ≤ v) :
    |(∑ i, ∑ j, corrected (perturb S p e h) W i j * corrected (perturb S p e h) W j i)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ))|
      ≤ (2*v*(48+96*m*r)*(12*ρ+24*r) + v^2*(48+96*m*r)^2)
        + (768*m*ρ*r^2 + 24*ρ^2) := by
  obtain ⟨row, tot, _⟩ := perturb_bounds A he H small
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hl := (show 0 ≤ ∑ j, |perturb S p e h i₀ j| from
    sum_nonneg (fun _ _ => abs_nonneg _)).trans (row i₀)
  exact (abs_sub_le _ _ _).trans (add_le_add
    (trace_replace _ W hv hl (perturb_symm S p e h) hw row tot) (perturb_lead A he H small))
end QD
end
end PartTraceReplace

-- TraceLinear.lean
section PartTraceLinear
/-!
Linear trace in the child Hessian expansion, C2 §D. Removing the pivot
coordinates from the parent block adds two identical sums by symmetry.
The double-counted corner consists exactly of the pivot's off-diagonal pairs.
-/

noncomputable section
namespace QD
open Finset Real Matrix
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r D v : ℝ}

def crossSum (H : Matrix ι ι ℝ) (b : Finset ι) :=
  ∑ i ∈ b, ∑ j ∈ b.erase i, H i j

theorem crossSum_bound {H : Matrix ι ι ℝ} {b : Finset ι} (hb : b.card = 4)
    (entry : ∀ i j, |H i j - (1:Matrix ι ι ℝ) i j| ≤ v) :
    |crossSum H b| ≤ 12*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (3*v) ?_)
  · rw [hb, nsmul_eq_mul, Nat.cast_ofNat]; linarith
  · intro i hi
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ v ?_)
    · rw [card_erase_of_mem hi, hb, nsmul_eq_mul]
      norm_num
    · intro j hj
      simpa only [Matrix.one_apply, if_neg (mem_erase.mp hj).1.symm, sub_zero] using entry i j

private lemma kept_neighbour_zero (S : Board ι) (e : Finset ι)
    (u : Finset ι → ℝ) (i j : ι) (hi : i ∈ e) : neighbour (kept S e) u i j = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  exact False.elim (disjoint_left.mp (mem_filter.mp hb').2 hib hi)

private lemma corner_neighbour (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (i j : ι) (hi : i ∈ e) (hj : j ∈ e) :
    neighbour S p i j = if j ∈ e.erase i then p e else 0 := by
  apply sum_eq_single_of_mem e (mem_filter.mpr ⟨he,hi⟩)
  intro b hb hne
  apply if_neg
  intro hj'
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  obtain ⟨hji,hjb⟩ := mem_erase.mp hj'
  exact hji (card_le_one.mp (lin.2 b hb' e he hne)
    j (mem_inter.mpr ⟨hjb,hj⟩) i (mem_inter.mpr ⟨hib,hi⟩))

variable [Fintype ι]

theorem neighbour_pairing (S : Board ι) (p : Finset ι → ℝ) (H : Matrix ι ι ℝ) :
    ∑ i, ∑ j, neighbour S p i j * H i j = ∑ b ∈ S, p b * crossSum H b := by
  have he (i : ι) : ∑ j, neighbour S p i j * H i j =
      ∑ b ∈ S, if i ∈ b then p b * ∑ j ∈ b.erase i, H i j else 0 := by
    rw [← sum_filter]
    exact neighbourEval S p i (H i)
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_mem, univ_inter, crossSum, mul_sum]

omit [Fintype ι] in
private lemma corner_pairing (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (H : Matrix ι ι ℝ) :
    ∑ i ∈ e, ∑ j ∈ e, neighbour S p i j * H i j = p e * crossSum H e := by
  rw [crossSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_sum]
  calc
    _ = ∑ j ∈ e, if j ∈ e.erase i then p e * H i j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [corner_neighbour lin he p i j hi hj, ite_mul, zero_mul]
    _ = _ := by rw [sum_ite_mem, inter_eq_right.mpr (erase_subset _ _)]

/-- Exact correction for padding the child matrix by zero at removed labels. -/
theorem trace_mask (lin : LinearBoard S) (he : e ∈ S) (p : Finset ι → ℝ)
    (h : ι → ℝ) (H : Matrix ι ι ℝ) (sym : H.transpose = H) :
    trace (H * Matrix.of (perturb S p e h)) =
      (∑ b ∈ kept S e, update p h b * crossSum H b)
      - (∑ b ∈ S, p b * crossSum H b)
      + 2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
      - p e * crossSum H e := by
  let f (i j : ι) := neighbour S p i j * H i j
  let f' (i j : ι) := neighbour (kept S e) (update p h) i j * H i j
  have fs (i j : ι) : f i j = f j i := by
    have hs : H i j = H j i := congrArg (fun M : Matrix ι ι ℝ => M j i) sym
    unfold f
    rw [neighbour_symm S p i j, hs]
  have h₁ : ∑ i, ∑ j, (if i ∈ e then f i j else 0) = ∑ i ∈ e, ∑ j, f i j := by
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
    rw [sum_comm]
  have h₂ : ∑ i, ∑ j, (if j ∈ e then f i j else 0) = ∑ i ∈ e, ∑ j, f i j := by
    rw [← h₁, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [fs i j]
  have h₃ : ∑ i, ∑ j, (if i ∈ e then (if j ∈ e then f i j else 0) else 0) =
      ∑ i ∈ e, ∑ j ∈ e, f i j := by
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
  have pt (i j : ι) :
      H i j * (Matrix.of (perturb S p e h)) j i =
        f' i j - f i j +
        (if i ∈ e then f i j else 0) + (if j ∈ e then f i j else 0) -
        (if i ∈ e then (if j ∈ e then f i j else 0) else 0) := by
    rw [Matrix.of_apply, perturb_symm S p e h j i]
    unfold perturb f f'
    by_cases hi : i ∈ e
    · by_cases hj : j ∈ e <;> simp [hi,hj,kept_neighbour_zero _ _ _ i j hi]
    · by_cases hj : j ∈ e
      · have hk := (neighbour_symm (kept S e) (update p h) i j).trans
          (kept_neighbour_zero S e _ j i hj)
        simp [hi,hj,hk]
      · simp [hi,hj]
        ring
  have ht : trace (H * Matrix.of (perturb S p e h)) =
      ∑ i, ∑ j, H i j * (Matrix.of (perturb S p e h)) j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [ht]
  simp only [pt, sum_sub_distrib, sum_add_distrib, h₁, h₂, h₃]
  unfold f f'
  rw [neighbour_pairing, neighbour_pairing, corner_pairing lin he]
  ring

omit [Fintype ι] in
private lemma weighted_hits (lin : LinearBoard S) (he : e ∈ S)
    (u : Finset ι → ℝ) :
    ∑ b ∈ S, u b * ((b ∩ e).card : ℝ) = (∑ b ∈ lost S e, u b) + 3 * u e := by
  rw [lost, sum_filter,
    show 3 * u e = ∑ b ∈ S, if b=e then 3 * u e else 0 by rw [sum_ite_eq', if_pos he],
    ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  by_cases hit : ¬ Disjoint b e
  · rw [if_pos hit]
    by_cases hbe : b = e
    · subst b
      rw [inter_self, lin.1 e he, if_pos rfl, Nat.cast_ofNat]
      ring
    · rw [meet_one lin he hb hbe hit, if_neg hbe, Nat.cast_one, mul_one, add_zero]
  · have hd := not_not.mp hit
    have hne : b ≠ e := by
      intro hbe
      subst b
      have hh := disjoint_iff_inter_eq_empty.mp hd
      rw [inter_self] at hh
      have h₄ := lin.1 e he
      simp [hh] at h₄
    rw [if_neg hit, if_neg hne, disjoint_iff_inter_eq_empty.mp hd, card_empty, Nat.cast_zero]
    ring

/-- Linear trace residual with the exact pivot correction. -/
theorem trace_linear_exact (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (h : ι → ℝ) (W : Finset ι → ι → ℝ)
    (H : Matrix ι ι ℝ) (sym : H.transpose = H) :
    trace (H * Matrix.of (perturb S p e h)) -
      (2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
       - ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e) =
      (∑ b ∈ kept S e, p b * crossSum H b *
        (exp (along h b) - 1 - along (W e) b)) -
      (∑ b ∈ lost S e, p b * crossSum H b * along (W e) b) +
      2 * p e * crossSum H e := by
  have split (u : Finset ι → ℝ) :
      ∑ b ∈ S, u b = (∑ b ∈ kept S e, u b) + ∑ b ∈ lost S e, u b :=
    (sum_filter_add_sum_filter_not S (fun b => Disjoint b e) u).symm
  have hk : ∑ b ∈ kept S e, p b * crossSum H b *
        (exp (along h b) - 1 - along (W e) b) =
       (∑ b ∈ kept S e, update p h b * crossSum H b)
       - (∑ b ∈ kept S e, p b * crossSum H b) -
         ∑ b ∈ kept S e, p b * crossSum H b * along (W e) b := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold update
    ring
  have ha : ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e =
      (∑ b ∈ lost S e, p b * crossSum H b) + 3 * (p e * crossSum H e) -
       ∑ b ∈ S, p b * crossSum H b * along (W e) b := by
    simp only [responseCoeff, mul_sub, sum_sub_distrib]
    exact congrArg (fun y : ℝ => y - ∑ b ∈ S, p b * crossSum H b * along (W e) b)
      (weighted_hits lin he (fun b => p b * crossSum H b))
  rw [trace_mask lin he p h H sym, ha, hk,
    split (fun b => p b * crossSum H b),
    split (fun b => p b * crossSum H b * along (W e) b)]
  ring

theorem trace_linear (A : Parent S p s g m ρ) (he : e ∈ S)
    (W : Finset ι → ι → ℝ) (step : Step S p s g e m r D h (W e)) (small : r ≤ 1/8)
    (H : Matrix ι ι ℝ) (sym : H.transpose = H) {v : ℝ} (hv : 0 ≤ v)
    (entry : ∀ i j, |H i j - (1:Matrix ι ι ℝ) i j| ≤ v) :
    |trace (H * Matrix.of (perturb S p e h)) -
      (2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
       - ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e)|
      ≤ 12*v*(m*(16*r^2 + 4*D) + 16*r + 2*ρ) := by
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hr := (abs_nonneg _).trans (step.small i₀)
  have hD := (abs_nonneg _).trans (step.error i₀)
  have rem (b : Finset ι) (hb : b ∈ S) :
      |exp (along h b) - 1 - along (W e) b| ≤ 16*r^2 + 4*D := by
    have hu := bound_along (A.lin.1 b hb) step.small
    have hu' := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    have ht := abs_exp_sub_one_sub_id_le (show |along h b| ≤ 1 by linarith)
    have hw : |along h b - along (W e) b| ≤ 4*D := by
      simpa only [along, sum_sub_distrib] using
        bound_along (x:=fun i => h i - W e i) (A.lin.1 b hb) step.error
    apply (abs_sub_le _ (along h b) _).trans
    linarith only [hu',ht,hw]
  have pay {T : Board ι} (sub : T ⊆ S) {f : Finset ι → ℝ} {a M : ℝ}
      (bound : ∀ b ∈ S, |f b| ≤ a) (ha : 0 ≤ a) (mass : ∑ b ∈ T, p b ≤ M) :
      |∑ b ∈ T, p b * crossSum H b * f b| ≤ 12*v*(M*a) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ b ∈ T, p b * (12*v*a) := by
        refine sum_le_sum fun b hb => ?_
        have h₀ := (A.weights b (sub hb)).1
        rw [mul_assoc, abs_mul, abs_of_nonneg h₀, abs_mul]
        apply mul_le_mul_of_nonneg_left _ h₀
        exact mul_le_mul (crossSum_bound (A.lin.1 _ (sub hb)) entry)
          (bound b (sub hb)) (abs_nonneg _) (by positivity)
      _ ≤ M * (12*v*a) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right mass (by positivity)
      _ = _ := by ring
  have keptmass : ∑ b ∈ kept S e, p b ≤ m := by
    rw [← A.total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun b hb _ => (A.weights b hb).1)
  have keep := pay (T:=kept S e) (filter_subset _ _)
    (f:=fun b => exp (along h b) - 1 - along (W e) b) rem (by positivity) keptmass
  have hit := pay (T:=lost S e) (filter_subset _ _) (f:=along (W e)) (a:=4*r)
    (fun b hb => bound_along (A.lin.1 b hb) step.linear) (by positivity) (A.loss he)
  have pivot : |2 * p e * crossSum H e| ≤ 12*v*(2*ρ) := by
    obtain ⟨hp0,hp⟩ := A.weights e he
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*p e)]
    have he' := mul_le_mul_of_nonneg_left (crossSum_bound (A.lin.1 e he) entry)
      (show 0 ≤ 2*p e by positivity)
    linarith only [he',mul_le_mul_of_nonneg_right hp hv]
  rw [trace_linear_exact A.lin he p h W H sym, sub_eq_add_neg]
  apply (abs_add_three _ _ _).trans
  rw [abs_neg]
  linarith only [keep,hit,pivot]
end QD
end
end PartTraceLinear

-- Work.lean
section PartWork
/-! Exact identities converting the two traces to the centered edge observable. -/
noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g w : ι → ℝ} {m C γ : ℝ}

theorem Regular.work (A : Regular S p s g m C γ) (he : e ∈ S)
    (hw : shifted S p s g m w = source S p e) :
    workTerm S p e w = 12*p e + (∑ i ∈ e, ((shiftedMat S p s g m)⁻¹-1) i i)
      + crossSum (shiftedMat S p s g m)⁻¹ e := by
  let D := shiftedMat S p s g m
  have du : IsUnit D.det := isUnit_iff_ne_zero.mpr A.det_ne
  have dc : D *ᵥ chi e = source S p e + chi e := by
    rw [show D = shiftedMat S p s g m from rfl, shiftedMat_mulVec]
    exact A.toParent.chi_shift he
  have dw : D *ᵥ w = source S p e := by rw [show D = shiftedMat S p s g m from rfl, shiftedMat_mulVec,hw]
  have hw' : chi e - w = D⁻¹ *ᵥ chi e := by
    have hu : D *ᵥ (chi e-w) = chi e := by rw [mulVec_sub,dc,dw,add_sub_cancel_left]
    have hn := congrArg (D⁻¹.mulVec) hu
    rwa [mulVec_mulVec,nonsing_inv_mul _ du,one_mulVec] at hn
  have lhs : workTerm S p e w + chi e ⬝ᵥ w = chi e ⬝ᵥ source S p e := by
    have sh : Dᵀ = D := shiftedMat_symm A.toParent
    have u := dotProduct_mulVec (chi e) D w
    rw [dw,← mulVec_transpose,sh,dc,add_dotProduct] at u
    exact u.symm
  have a : chi e ⬝ᵥ source S p e = 12*p e := by
    have q : chi e ⬝ᵥ source S p e = ∑ i ∈ e, source S p e i := by
      simp [dotProduct,chi,ite_mul]
    rw [q,sum_congr rfl (fun i (hi : i ∈ e) => show source S p e i = 3*p e by
      rw [source,if_pos hi]),sum_const,nsmul_eq_mul,A.lin.1 _ he]
    push_cast
    ring
  have q (i) (hi : i ∈ e) : -w i = (D⁻¹-1) i i + ∑ j ∈ e.erase i, D⁻¹ i j := by
    have t := congrFun hw' i
    simp [Matrix.mulVec,dotProduct,chi,hi,mul_ite] at t
    rw [← add_sum_erase e _ hi] at t
    simp only [Matrix.sub_apply,Matrix.one_apply_eq]
    linarith only [t]
  have b : -(chi e ⬝ᵥ w) = (∑ i ∈ e, (D⁻¹-1) i i) + crossSum D⁻¹ e := by
    have u := sum_congr (s₁:=e) rfl q
    rw [sum_neg_distrib,sum_add_distrib] at u
    simpa [dotProduct,chi,ite_mul,crossSum] using u
  change _ = 12*p e + (∑ i ∈ e,(D⁻¹-1) i i) + crossSum D⁻¹ e
  linarith only [a,b,lhs]

theorem Regular.beta (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (hg : (shiftedMat S p s g m).mulVec g = g) :
    (∑ i ∈ e, ∑ j, neighbour S p i j * (shiftedMat S p s g m)⁻¹ i j) =
       -(∑ i ∈ e, ((shiftedMat S p s g m)⁻¹-1) i i) - 1/m := by
  let D := shiftedMat S p s g m
  have du : IsUnit D.det := isUnit_iff_ne_zero.mpr A.det_ne
  have hg' : D⁻¹ *ᵥ g = g := by
    have u := congrArg (D⁻¹).mulVec (show D *ᵥ g = g from hg)
    rw [mulVec_mulVec,nonsing_inv_mul _ du,one_mulVec] at u
    exact u.symm
  have hi (i : ι) : (∑ j, neighbour S p i j * D⁻¹ i j) =
      -(D⁻¹-1) i i - |g i| * (1/(2*m)) := by
    have t : ∑ j, D i j * D⁻¹ i j = 1 := by
      have sym : (D⁻¹)ᵀ = D⁻¹ := A.inverseSymm
      change (D * (D⁻¹)ᵀ) i i = 1
      rw [sym,mul_nonsing_inv _ du,Matrix.one_apply_eq]
    have u (j) : D i j * D⁻¹ i j = (1:Matrix ι ι ℝ) i j * D⁻¹ i j +
        neighbour S p i j * D⁻¹ i j + (D⁻¹ i j*g j) * (g i/(2*m)) := by
      rw [show D i j = _ from shiftedMat_entry A.toParent i j,offMatrix]
      ring
    simp only [u,sum_add_distrib,← sum_mul] at t
    have diag : ∑ j, (1:Matrix ι ι ℝ) i j * D⁻¹ i j = D⁻¹ i i := by
      change ((1:Matrix ι ι ℝ) * (D⁻¹)ᵀ) i i = _
      rw [one_mul,Matrix.transpose_apply]
    have gg : g i * (g i/(2*m)) = |g i| * (1/(2*m)) := by
      have eq : g i ^ 2 = |g i| := by
        rcases sgn i with a | a
        · simp [a]
        · rw [← sq_abs,a,one_pow]
      rw [← mul_div_assoc,← sq,eq,← mul_div_assoc,mul_one]
    rw [diag,show ∑ j, D⁻¹ i j * g j = g i from congrFun hg' i,gg] at t
    simp only [Matrix.sub_apply,Matrix.one_apply_eq]
    linarith only [t]
  change (∑ i ∈ e, ∑ j, neighbour S p i j * D⁻¹ i j) = _
  simp only [hi,sum_sub_distrib,sum_neg_distrib,← sum_mul]
  rw [show ∑ i ∈ e, |g i| = 2 from A.axesCount _ he]
  unfold D
  ring
end QD
end
end PartWork

-- Expand.lean
section PartExpand
/-! Scale the trace and logarithm estimates before combining them.
The threshold and constants depend only on C and K. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m C γ K : ℝ} {N : ℕ}

def rowX (C K : ℝ) := K*(12*C+24*(8*K*C))
def massX (C K : ℝ) := K*(48+96*(8*K*C))
def rowZ (C K : ℝ) := rowX C K + 4*(K*2*C)+2
def massZ (C K : ℝ) := massX C K + 4*(K+1)+4
def cutErr (C K : ℝ) := 8*rowX C K*(K*2*C) + 16*(K*2*C)^2 + (2*(massX C K+4*(K+1))+4)
def quadErr (C K : ℝ) :=
  (2*(K*2*C)*(48+96*(8*K*C))*(12*C+24*(8*K*C)) + (K*2*C)^2*(48+96*(8*K*C))^2)
  + (768*C*(8*K*C)^2 + 24*C^2)
def detErr (C K : ℝ) := 2*massZ C K*(rowZ C K)^2 + (cutErr C K+quadErr C K)/2
def big (C K : ℝ) := max (threshold C K) (2*rowZ C K)
def hitSum (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) :=
  ∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ)

lemma corrected_trace (P W : ι → ι → ℝ) (H : Matrix ι ι ℝ)
    (hw : ∀ i j, W i j = (H-1) i j) :
    trace (H * Matrix.of P * (H * Matrix.of P)) =
    ∑ i, ∑ j, corrected P W i j * corrected P W j i := by
  have E (i j) : corrected P W i j = (H * Matrix.of P) i j := by
    have eq : ((H-1)* Matrix.of P) i j = (H* Matrix.of P) i j - P i j := by
      rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.of_apply]
    rw [corrected]
    simp only [hw]
    change P i j + ((H-1) * Matrix.of P) i j = _
    rw [eq,add_sub_cancel]
  simp only [E,Matrix.trace,Matrix.diag_apply]
  exact sum_congr rfl fun i _ => Matrix.mul_apply

theorem Regular.quad (A : Regular S p s g m C γ) (he : e ∈ S)
    (hk : K = invConstant C γ) (large : threshold C K ≤ m)
    (H : UniformStep S p s g e m C K h w) :
    |trace (xMat S p s g m e h * xMat S p s g m e h) - hitSum S p e| ≤
      quadErr C K / m^2 := by
  obtain ⟨k,c,hr,_⟩ := A.parameters large hk
  let W := (shiftedMat S p s g m)⁻¹-1
  have entry (i j) : |W i j| ≤ K*2*(C/m) := by
    rw [hk]
    exact A.inverseBounds.1 i j
  have q := corrected_lead A.toParent he H hr (fun i j => W i j)
    (by positivity : 0 ≤ K*2*(C/m)) entry
  rw [xMat, corrected_trace _ (fun i j => W i j) _ (fun _ _ => rfl)]
  refine q.trans_eq ?_
  have hm : 0 < m := by linarith only [A.size]
  rw [show 96*m*(8*K*(C/m)) = 96*(8*K*C) by field_simp]
  unfold quadErr
  field_simp

theorem Regular.logExpansion (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : UniformStep S p s g e N C K h w) :
    |gammaChange S p s g N e h - (trace (xMat S p s g N e h)
      + (∑ i ∈ e, ((shiftedMat S p s g N)⁻¹-1) i i) + 1/(N:ℝ) - hitSum S p e/2)| ≤
        detErr C K / (N:ℝ)^2 := by
  obtain ⟨l,u⟩ := max_le_iff.mp large
  obtain ⟨k,c,hr,_⟩ := A.parameters l hk
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hn : 1 < N := by exact_mod_cast A.size
  have hm2 : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hc : 0 < C := by linarith only [A.cap]
  have bounds := A.zBounds he H hr hm2
  rw [← hk] at bounds
  dsimp only at bounds
  rw [show 96*(N:ℝ)*(8*K*(C/N)) = 96*(8*K*C) by field_simp,
    show K*(12*(C/N)+24*(8*K*(C/N))) = rowX C K/N by unfold rowX;ring,
    show K*2*(C/N) = K*2*C/N by ring,
    show rowX C K/N + 4*(K*2*C/N) + 2/N = rowZ C K/N by unfold rowZ;ring] at bounds
  obtain ⟨row,tot,qc⟩ := bounds
  have cut : |trace (zMat S p s g N e h * zMat S p s g N e h) -
          trace (xMat S p s g N e h * xMat S p s g N e h)| ≤ cutErr C K/(N:ℝ)^2 := by
    refine qc.trans_eq ?_
    unfold cutErr massX
    ring
  have hs : rowZ C K/N ≤ 1/2 := by rw [div_le_iff₀ hm]; linarith only [u]
  have rz : 0 ≤ rowZ C K/N := by unfold rowZ rowX; positivity
  obtain ⟨ne,taylor⟩ := logDetError (zMat S p s g N e h) (L:=massZ C K) rz hs row tot
  rw [gammaChange,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,
    A.detRatio sgn H.balanced,Real.log_mul A.det_ne ne,add_sub_cancel_left]
  rw [A.zTrace he sgn] at taylor
  have quad := A.quad he hk l H
  rw [abs_le] at cut quad taylor ⊢
  rw [show detErr C K / (N:ℝ)^2 = 2*massZ C K*(rowZ C K/N)^2 +
    (cutErr C K/(N:ℝ)^2 + quadErr C K/(N:ℝ)^2)/2 by unfold detErr;ring]
  constructor <;> linarith only [taylor,quad,cut]

end QD
end
end PartExpand

-- Centered.lean
section PartCentered
/-! The leading term depends on the chosen pivot. It vanishes under the
parent deletion law. The error after subtracting it is uniform in the pivot. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h : ι → ℝ} {m C γ K : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def score (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (b : Finset ι) :=
  6*p b + crossSum (shiftedMat S p s g m)⁻¹ b

def linearErr (C K : ℝ) :=
  12*(K*2*C)*((16*(8*K*C)^2+4*errorCoeff K*C^2) + 16*(8*K*C) + 2*C)
def detConstant (C K : ℝ) := detErr C K + linearErr C K
def uniformConstant (C K : ℝ) := remainderConstant C K + detConstant C K

omit [Fintype ι] in
theorem score_eq (S : Board ι) (p : Finset ι → ℝ) (W : Finset ι → ι → ℝ)
    (e : Finset ι) (t : Finset ι → ℝ) :
    centeredTerm S p (fun b => 6*p b+t b) W e + 3*sqLead S p e (W e) =
      (∑ b ∈ S, p b*t b*responseCoeff W b e) + hitSum S p e/2 - (6*p e + t e) := by
  rw [centeredTerm,sqLead,hitSum,sub_add_eq_add_sub,mul_sum,div_eq_mul_inv,sum_mul,
     ← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  unfold responseCoeff
  ring

theorem Regular.detCentered (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : UniformStep S p s g e N C K (X e) (W e)) :
    |discrepancy S p s g N X W e + centeredTerm S p (score S p s g N) W e| ≤
      detConstant C K/(N:ℝ)^2 := by
  have lg := (max_le_iff.mp large).1
  obtain ⟨k,c,hr,_⟩ := A.parameters lg hk
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  let M := (shiftedMat S p s g N)⁻¹
  have entry (i j) : |M i j - (1:Matrix ι ι ℝ) i j| ≤ K*2*(C/(N:ℝ)) := by
    rw [hk]
    exact A.inverseBounds.1 i j
  have lin := trace_linear A.toParent he W H hr M A.inverseSymm
    (by positivity : 0 ≤ K*2*(C/(N:ℝ))) entry
  rw [show 12*(K*2*(C/(N:ℝ)))*((N:ℝ)*(16*(8*K*(C/(N:ℝ)))^2 +
    4*(errorCoeff K*(C/(N:ℝ))^2))+16*(8*K*(C/(N:ℝ)))+2*(C/(N:ℝ))) =
    linearErr C K/(N:ℝ)^2 by unfold linearErr; field_simp] at lin
  have beta := A.beta he sgn (A.gaugeEigen sgn)
  have work := A.work he H.response
  have logerr := A.logExpansion he sgn hk large H
  have sc := score_eq S p W e (crossSum M)
  unfold M at lin sc
  unfold discrepancy targetChange tLead score
  unfold xMat at logerr
  rw [abs_le] at lin logerr ⊢
  rw [detConstant,add_div]
  constructor <;> linarith only [beta,work,logerr,lin,sc]

theorem Regular.pointwise (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : Outcome S p s g z e N C K (X e) (W e)) :
    |2*drift S p s g z N e (X e) - centeredTerm S p (score S p s g N) W e| ≤
      uniformConstant C K/(N:ℝ)^2 := by
  have a := A.detCentered he sgn hk large (X:=X) (W:=W) H.step
  have b := H.predictor
  unfold discrepancy at a
  rw [abs_le] at a b ⊢
  rw [uniformConstant,add_div]
  constructor <;> linarith only [a,b]

theorem Regular.meanDrift (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e)) :
    |mean S p N (fun e => drift S p s g z N e (X e))| ≤
      uniformConstant C K/(2*(N:ℝ)^2) := by
  exact A.mean_abs out (A.centeredComparison sgn out (score S p s g N)
    (fun e he => A.detCentered he sgn hk large (X:=X) (W:=W) (out e he).step))

end QD
end
end PartCentered

-- Bias.lean
section PartBias
/-! A bound on the leading centered term for every pivot, including the
crossing step when the next board ceases to be regular. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m C γ : ℝ}

def biasConstant (C K : ℝ) := (6 + 24*K)*C*(5 + 32*K*C)

theorem Regular.hit_sum (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∑ b ∈ S, p b * ((b ∩ e).card : ℝ) ≤ 4 := by
  simp_rw [← chi_along]
  rw [← dot_load]
  have hid : (∑ i, chi e i * load S p i) = ∑ i ∈ e, load S p i := by
    simp [chi, ite_mul]
  rw [hid]
  have ht := sum_le_card_nsmul e (load S p) 1 (fun i _ => (A.toParent.load_bounds i).2)
  simpa [A.lin.1 e he] using ht

theorem Regular.bias (A : Regular S p s g m C γ) (he : e ∈ S)
    (W : Finset ι → ι → ℝ)
    (H : UniformStep S p s g e m C (invConstant C γ) h (W e)) :
    |centeredTerm S p (fun b => 6*p b + crossSum (shiftedMat S p s g m)⁻¹ b) W e|
      ≤ biasConstant C (invConstant C γ) / m := by
  let K := invConstant C γ
  let M := (6 + 24*K)*C/m
  let r := 8*K*(C/m)
  let B (b : Finset ι) := 6*p b + crossSum (shiftedMat S p s g m)⁻¹ b
  have hm : 0 < m := by linarith only [A.size]
  have hc : 0 < C := by linarith only [A.cap]
  have hg := A.margin
  have hk : 0 < K := by unfold K invConstant; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hB (b : Finset ι) (hb : b ∈ S) : |B b| ≤ M := by
    obtain ⟨hb0,hbp⟩ := A.weights b hb
    have hu := crossSum_bound (A.lin.1 b hb) A.inverseBounds.1
    unfold B M K
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 6*p b)]
    rw [mul_div_assoc]
    linarith only [hu,hbp]
  have hab (b : Finset ι) (hb : b ∈ S) :
      |responseCoeff W b e| ≤ ((b ∩ e).card : ℝ) + 4*r := by
    have hl : ∀ i, |W e i| ≤ r := H.linear
    rw [responseCoeff, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (bound_along (A.lin.1 _ hb) hl)
  have hc₁ : ∑ b ∈ S, p b * |responseCoeff W b e| ≤ 4 + 32*K*C := by
    apply (sum_le_sum (s:=S) (fun b hb =>
      mul_le_mul_of_nonneg_left (hab b hb) (A.weights b hb).1)).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, A.total]
    have hr : m*(4*r) = 32*K*C := by unfold r; field_simp; norm_num
    rw [hr]
    exact add_le_add (A.hit_sum he) le_rfl
  have hc₂ : |∑ b ∈ S, p b * B b * responseCoeff W b e| ≤ M*(4 + 32*K*C) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hc₁ hM)
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hb0 := (A.weights b hb).1
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB b hb) hb0) (abs_nonneg _))
    exact le_of_eq (by ring)
  change |(∑ b ∈ S, p b * B b * responseCoeff W b e) - B e| ≤ biasConstant C K / m
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply (add_le_add hc₂ (hB e he)).trans
  unfold M biasConstant
  exact le_of_eq (by ring)
end QD
end
end PartBias

-- Stability.lean
section PartStability
/-! Common columns under a single deletion on any masked ordinary board.
The budget is one pivot column plus two diagonals through each of the
tested rows. No probabilistic induction is claimed. -/
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R C : Finset (Fin n)}

private def diagHits (x : Square n) (i : Fin n) (U : Finset (Fin n)) :=
  U.filter (fun j => diff (i,j) = diff x) ∪ U.filter (fun j => plus (i,j) = plus x)

private lemma atMostTwo (x : Square n) (i : Fin n) (U : Finset (Fin n)) :
    (diagHits x i U).card ≤ 2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (show (U.filter (fun j => diff (i,j) = diff x)).card ≤ 1 from ?_)
    (show (U.filter (fun j => plus (i,j) = plus x)).card ≤ 1 from ?_)
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (diff_eq_iff (i,j) (i,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (plus_eq_iff (i,j) (i,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega

private lemma survives {x : Square n} {U : Finset (Fin n)} {i j : Fin n}
    (hi : i ≠ x.1) (hj : j ≠ x.2) (hu : j ∈ U) (ha : j ∉ diagHits x i U)
    (ht : (i,j) ∈ T) : (i,j) ∈ remove T x := by
  apply mem_filter.mpr
  refine ⟨ht,hi,hj,?_,?_⟩
  · exact fun h => ha (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu,h⟩)))
  · exact fun h => ha (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,h⟩)))

/-- The two rows need not be distinct. The pivot need not be in the support. -/
theorem overlapAfter {d : ℝ} (x : Square n) (overlap : ∀ i ∈ R, ∀ l ∈ R,
    ∃ U : Finset (Fin n), U ⊆ C ∧ d ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ i ∈ R.erase x.1, ∀ l ∈ R.erase x.1,
      ∃ V : Finset (Fin n), V ⊆ C.erase x.2 ∧ d-5 ≤ (V.card : ℝ) ∧
        ∀ j ∈ V, (i,j) ∈ remove T x ∧ (l,j) ∈ remove T x := by
  intro i hi l hl
  obtain ⟨hin,hir⟩ := mem_erase.mp hi
  obtain ⟨hln,hlr⟩ := mem_erase.mp hl
  obtain ⟨U,sub,size,pairs⟩ := overlap i hir l hlr
  let B := insert x.2 (diagHits x i U ∪ diagHits x l U)
  have small : B.card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (atMostTwo x i U) (atMostTwo x l U))) 1)
  have live (j : Fin n) (h : j ∈ U \ B) :
      j ∈ U ∧ j ≠ x.2 ∧ j ∉ diagHits x i U ∧ j ∉ diagHits x l U := by
    simpa only [B,mem_sdiff,mem_insert,not_or,mem_union] using h
  refine ⟨U \ B,?_,?_,?_⟩
  · intro j hj
    exact mem_erase.mpr ⟨(live j hj).2.1,sub (live j hj).1⟩
  · have sz : U.card ≤ (U \ B).card + 5 :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left small _)
    have sz' : (U.card : ℝ) ≤ ((U \ B).card : ℝ) + 5 := by exact_mod_cast sz
    linarith only [size,sz']
  · intro j hj
    obtain ⟨hu,hj',ha,hb⟩ := live j hj
    exact ⟨survives hin hj' hu ha (pairs j hu).1,survives hln hj' hu hb (pairs j hu).2⟩

theorem overlapHalf {κ m : ℝ} (x : Square n) (hk : 0 ≤ κ) (large : 10 ≤ κ*m)
    (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ U : Finset (Fin n), U ⊆ C ∧
      κ*m ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ i ∈ R.erase x.1, ∀ l ∈ R.erase x.1,
      ∃ V : Finset (Fin n), V ⊆ C.erase x.2 ∧ (κ/2)*(m-1) ≤ (V.card : ℝ) ∧
        ∀ j ∈ V, (i,j) ∈ remove T x ∧ (l,j) ∈ remove T x := by
  intro i hi l hl
  obtain ⟨V,sub,sz,pairs⟩ := overlapAfter x overlap i hi l hl
  exact ⟨V,sub,by linarith only [sz,hk,large],pairs⟩

end QD.Queens
end PartStability

-- Child.lean
section PartChild
/-! Preservation of relaxed margins for one step. The constants change,
so the same asymptotic threshold is not asserted for a second step. -/
noncomputable section
namespace QD.Queens
open Finset Real
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z h w : Label n → ℝ} {C c δ κ : ℝ}

private lemma expHalf {u : ℝ} (hu : |u| ≤ 1/2) :
    1/2 ≤ exp u ∧ exp u ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor
  · linarith only [hl,add_one_le_exp u]
  · have H := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    exact (Real.exp_le_exp.mpr hr).trans (H.trans (by norm_num))

private lemma activeAxes (x : Square n) (i : Label n) :
    i ∈ rows (R.erase x.1) ∪ cols (U.erase x.2) ↔
      i ∉ labels x ∧ i ∈ rows R ∪ cols U := by
  rcases i with (i|i)|(i|i) <;>
    simp [rows,cols,rowTag,colTag,labels]

private lemma shiftedWeight {m p u : ℝ} (hm : 3 ≤ m) (hc : 0 < c)
    (hC : 1 ≤ C) (hp : c/m ≤ p ∧ p ≤ C/m) (hu : |u| ≤ 1/2) :
    (c/4)/(m-1) ≤ p*exp u ∧ p*exp u ≤ (2*C)/(m-1) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp.1
  obtain ⟨hl,hr⟩ := expHalf hu
  constructor
  · refine le_trans ?_ (mul_le_mul hp.1 hl (by norm_num) hp0)
    field_simp
    nlinarith
  · refine le_trans (mul_le_mul hp.2 hr (exp_pos _).le (by positivity)) ?_
    field_simp
    linarith

private lemma cellChange (bounds : ∀ i, |h i| ≤ 1/8) (y : Square n) :
    |along h (labels y)| ≤ 1/2 := by
  refine (abs_sum_le_sum_abs h (labels y)).trans ?_
  have hi := sum_le_card_nsmul (labels y) (fun i => |h i|) (1/8) (fun i _ => bounds i)
  rw [labelCard,nsmul_eq_mul] at hi
  exact hi.trans (by norm_num)

theorem Margins.child (A : Margins T R U P s z C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ))
    (x : Square n) (hx : x ∈ T)
    (H : Outcome (support T) P s (signed R U) z (labels x)
      R.card C (boardK C c δ κ) h w) :
    Margins (remove T x) (R.erase x.1) (U.erase x.2)
      (update P h) (nextSlack s (labels x) h) (trim (z+h) (labels x))
      (2*C) (c/4) (min 1 (δ/2)) (κ/2) := by
  have hm : 3 ≤ (R.card:ℝ) := by exact_mod_cast size
  have sz := (removeSizes A.mask hx).1
  have sz' : ((R.erase x.1).card:ℝ) = (R.card:ℝ)-1 := by
    rw [sz,Nat.cast_sub (show 1 ≤ R.card by omega),Nat.cast_one]
  have box := (A.regular.parameters large rfl).2.2.1
  have bounds (i : Label n) : |h i| ≤ 1/8 := (H.step.small i).trans box
  refine ⟨removeMasked A.mask x,by omega,by linarith [A.caps],
    div_pos A.lo (by norm_num),lt_min zero_lt_one (div_pos A.floor (by norm_num)),
    div_pos A.overlap (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · rw [←delete]
    exact H.step.balanced
  · intro i hi
    obtain ⟨hne,old⟩ := (activeAxes x i).mp hi
    rw [nextSlack,if_neg hne,A.axis i old,zero_mul]
  · intro i hi
    by_cases hit : i ∈ labels x
    · simp [nextSlack,trim,hit]
    · have off : i ∉ rows R ∪ cols U :=
        fun h0 => mem_compl.mp hi ((activeAxes x i).mpr ⟨hit,h0⟩)
      have hd := (A.diag i (mem_compl.mpr off)).1
      have hh := (expHalf (show |h i| ≤ 1/2 by linarith only [bounds i])).1
      have ht : δ/2 ≤ nextSlack s (labels x) h i := by
        rw [nextSlack,if_neg hit]
        have := mul_le_mul hd hh (by norm_num) (A.floor.le.trans hd)
        linarith only [this]
      refine ⟨(min_le_right _ _).trans ht,?_⟩
      rcases H.slacks i with h0 | h0
      · linarith only [ht,h0,A.floor]
      · exact h0
  · intro y hy
    apply H.weights
    rw [delete]
    exact mem_image_of_mem _ hy
  · intro y hy
    rw [sz']
    exact shiftedWeight hm A.lo A.caps (A.weights y (mem_filter.mp hy).1) (cellChange bounds y)
  · rw [sz']
    exact overlapHalf x A.overlap.le many A.pairs

/-- The deletion produced by oneQueen simultaneously obeys its error
    estimates and the relaxed margins on the actual residual support. -/
theorem oneQueenChild (A : Margins T R U P s z C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ))
    (x : Square n) (hx : x ∈ T) :
    ∃ h w, Outcome (support T) P s (signed R U) z (labels x)
      R.card C (boardK C c δ κ) h w ∧
    Margins (remove T x) (R.erase x.1) (U.erase x.2)
      (update P h) (nextSlack s (labels x) h) (trim (z+h) (labels x))
      (2*C) (c/4) (min 1 (δ/2)) (κ/2) := by
  obtain ⟨h,w,H,_⟩ := oneQueen A large x hx
  exact ⟨h,w,H,A.child large size many x hx H⟩

end QD.Queens
end
end PartChild

-- Deletion.lean
section PartDeletion
/-! Simultaneous one-step certificate for an ordinary board. The mean is
taken over the actual allowed squares, including any pivot that leaves
the original class of margins. No regularity is assumed of a child. -/
noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ}

abbrev Family (n : ℕ) := Finset (Label n) → Label n → ℝ

def change (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (X : Family n) (x : Square n) :=
  logF (support (remove T x)) (update P (X (labels x)))
    (nextSlack s (labels x) (X (labels x))) (signed (R.erase x.1) (U.erase x.2))
    (trim (z+X (labels x)) (labels x)) (R.erase x.1).card -
    logF (support T) P s (signed R U) z R.card - Real.log (P (labels x))

def leading (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s : Label n → ℝ) (W : Family n) (x : Square n) :=
  centeredTerm (support T) P (score (support T) P s (signed R U) R.card) W (labels x)

lemma change_eq (A : Masked T R U) (x : Square n) (hx : x ∈ T)
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (X : Family n) :
    change T R U P s z X x =
    drift (support T) P s (signed R U) z R.card (labels x) (X (labels x)) := by
  rw [change,drift,trimSigned,delete,(removeSizes A hx).1]

lemma signedValues (R U : Finset (Fin n)) (i : Label n) :
    signed R U i = 0 ∨ |signed R U i| = 1 := by
  by_cases a : i ∈ rows R <;> by_cases b : i ∈ cols U <;> simp [signed,a,b]

lemma sumOver (T : Finset (Square n)) (f : Finset (Label n) → ℝ) :
    ∑ e ∈ support T, f e = ∑ x ∈ T, f (labels x) :=
  sum_image labelsInjective.injOn

structure Deletion (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (C c δ κ : ℝ) (X W : Family n) : Prop where
  law : ∑ x ∈ T, P (labels x) / R.card = 1
  positive : ∀ x ∈ T, 0 < P (labels x) / R.card
  outcome : ∀ x ∈ T, Outcome (support T) P s (signed R U) z (labels x) R.card
    C (boardK C c δ κ) (X (labels x)) (W (labels x))
  child : ∀ x ∈ T, Margins (remove T x) (R.erase x.1) (U.erase x.2)
    (update P (X (labels x))) (nextSlack s (labels x) (X (labels x)))
    (trim (z+X (labels x)) (labels x)) (2*C) (c/4) (min 1 (δ/2)) (κ/2)
  localError : ∀ x ∈ T, |2*change T R U P s z X x - leading T R U P s W x| ≤
    uniformConstant C (boardK C c δ κ)/(R.card:ℝ)^2
  localSize : ∀ x ∈ T, |leading T R U P s W x| ≤ biasConstant C (boardK C c δ κ)/R.card
  centered : ∑ x ∈ T, P (labels x)/R.card * leading T R U P s W x = 0
  expected : |∑ x ∈ T, P (labels x)/R.card * change T R U P s z X x| ≤
    uniformConstant C (boardK C c δ κ)/(2*(R.card:ℝ)^2)

theorem oneQueenDeletion (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ)) :
    ∃ X W, Deletion T R U P s z C c δ κ X W := by
  have B := A.regular
  have L := (max_le_iff.mp large).1
  have hm : 0 < (R.card:ℝ) := by linarith only [B.size]
  have E (e : Finset (Label n)) : ∃ h w, e ∈ support T →
      Outcome (support T) P s (signed R U) z e R.card C (boardK C c δ κ) h w := by
    by_cases he : e ∈ support T
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨h,w,H,_⟩ := oneQueen A L x hx
      exact ⟨h,w,fun _ => H⟩
    exact ⟨0,0,fun h => False.elim (he h)⟩
  choose X W H using E
  have HH (x) (hx : x ∈ T) := H (labels x) (mem_image_of_mem _ hx)
  have sgn := signedValues R U
  refine ⟨X,W,?_,?_,HH,fun x hx => A.child L size many x hx (HH x hx),?_,?_,?_,?_⟩
  · have total := B.total
    rw [sumOver] at total
    simp only [div_eq_mul_inv,←sum_mul,total,mul_inv_cancel₀ hm.ne']
  · intro x hx
    rw [A.logs x hx]
    exact div_pos (Real.exp_pos _) hm
  · intro x hx
    rw [change_eq A.mask x hx]
    exact B.pointwise (mem_image_of_mem _ hx) sgn rfl large (X:=X) (W:=W) (HH x hx)
  · intro x hx
    exact B.bias (mem_image_of_mem _ hx) W (HH x hx).step
  · have c0 := B.centered sgn W (fun e he => (H e he).step.response)
      (score (support T) P s (signed R U) R.card)
    rw [sumOver] at c0
    simp only [leading,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,←sum_mul,c0,zero_mul]
  · have u := B.meanDrift sgn rfl large (X:=X) (W:=W) H
    rw [mean,sumOver] at u
    refine le_trans (le_of_eq (congrArg (fun a : ℝ => |a|) ?_)) u
    simp only [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun x hx => by rw [change_eq A.mask x hx]; ring

end QD.Queens
end
end PartDeletion

-- Track.lean
section PartTrack
/-! Conditional motion of one tracked log label. On the deletion step that
kills the label, freeze both the log and its reference at their old values. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g z : ι → ℝ} {C γ K a D : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def frozen (X : Finset ι → ι → ℝ) (i : ι) (a : ℝ) (e : Finset ι) :=
  if i ∈ e then 0 else X e i - a

theorem Regular.frozenMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (ha : |a| ≤ D/N) :
    (∀ e ∈ S, |frozen X i a e| ≤ (8*K*C+D)/N) ∧
    |mean S p N (frozen X i a) - ((1-s i-axisHalf g i)/N-a)| ≤
      (errorCoeff K*C^2+8*K*C+D)/(N:ℝ)^2 := by
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hr := (A.parameters large hk).1
  have hc : 0 < C := by linarith only [A.cap]
  have r : 0 ≤ (8*K*C+D)/N := by
    rw [add_div]
    exact add_nonneg (by positivity) ((abs_nonneg _).trans ha)
  have size (e) (he : e ∈ S) : |X e i - a| ≤ (8*K*C+D)/N := by
    refine (abs_sub _ _).trans ?_
    rw [add_div,show 8*K*C/N = 8*K*(C/N) by ring]
    exact add_le_add ((out e he).step.small i) ha
  refine ⟨fun e he => by unfold frozen; split; exact (abs_zero).trans_le r; exact size e he,?_⟩
  have skip : |mean S p N (fun e => chi e i * (X e i-a))| ≤ (8*K*C+D)/(N:ℝ)^2 := by
    have eq : (∑ e ∈ S, p e * (chi e i * (X e i-a))) =
        ∑ e ∈ star S i, p e * (X e i-a) := by
      simp [star,sum_filter,chi,ite_mul,mul_ite]
    rw [mean,eq,abs_div,abs_of_pos hm,show (8*K*C+D)/(N:ℝ)^2 = ((8*K*C+D)/N)/N by ring]
    apply div_le_div_of_nonneg_right _ hm.le
    have t := bound_block (A:=star S i) (p:=p) (f:=fun b => X b i-a) (fun b hb => (A.weights b (mem_filter.mp hb).1).1)
      (fun b hb => size b (mem_filter.mp hb).1)
    exact t.trans (mul_le_of_le_one_left r (A.toParent.load_bounds i).2)
  have diff := avg_bound (m:=(N:ℝ)) (F:=fun b => X b i-W b i) hm A.total
    (fun b hb => (A.weights b hb).1) (fun b hb => (out b hb).step.error i)
  have resp := congrFun (A.response_sum sgn W (fun b hb => (out b hb).step.response)) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,sum_sub_distrib] at resp
  have eq : ∑ b ∈ S, p b * chi b i = load S p i := by
    simp [load,star,sum_filter,chi,mul_ite]
  rw [eq] at resp
  have resp' : ∑ b ∈ S, p b * W b i = 1-s i-axisHalf g i := by linarith only [resp,A.bal i]
  have expa (b) : p b * frozen X i a b =
      p b * (X b i-W b i) + p b * W b i - p b * a - p b*(chi b i*(X b i-a)) := by
    by_cases h : i ∈ b <;> simp [h,chi,frozen] <;> ring
  rw [mean,sum_congr rfl (fun b (_ : b ∈ S) => expa b),sum_sub_distrib,sum_sub_distrib,
    sum_add_distrib,resp',← sum_mul,A.total,sub_div,sub_div,add_div,mul_div_cancel_left₀ _ hm.ne']
  unfold mean at diff skip
  rw [abs_le] at diff skip ⊢
  rw [show (errorCoeff K*C^2+8*K*C+D)/(N:ℝ)^2 =
    errorCoeff K*(C/N)^2+(8*K*C+D)/(N:ℝ)^2 by ring]
  constructor <;> linarith only [diff,skip]
end QD
end
end PartTrack

-- Count.lean
section PartCount
/-! Exact counting on every residual board. Packed cells form a set,
so choosing the next queen distinguishes one of its m elements. -/

noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ}

def packings (T : Finset (Square n)) (m : ℕ) : Finset (Finset (Square n)) :=
  (T.powersetCard m).filter fun V =>
    ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (labels x) (labels y)

def count (T : Finset (Square n)) (m : ℕ) : ℝ := ((packings T m).card : ℝ)

theorem mem_packings {V T : Finset (Square n)} {m : ℕ} :
    V ∈ packings T m ↔ V ⊆ T ∧ V.card = m ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (labels x) (labels y) := by
  simp only [packings,mem_filter,mem_powersetCard,and_assoc]

theorem mem_remove {x y : Square n} {T : Finset (Square n)} :
    y ∈ remove T x ↔ y ∈ T ∧ Disjoint (labels y) (labels x) := by
  simp only [remove,mem_filter,disjoint_iff]

@[simp] theorem count_zero (T : Finset (Square n)) : count T 0 = 1 := by
  have he : packings T 0 = {∅} := by
    ext V
    rw [mem_packings,mem_singleton,card_eq_zero]
    exact ⟨fun h => h.2.1,by rintro rfl; simp⟩
  simp [count,he]

theorem count_nonneg (T : Finset (Square n)) (m : ℕ) : 0 ≤ count T m :=
  Nat.cast_nonneg _

theorem packed_at {T : Finset (Square n)} (x : Square n) (hx : x ∈ T)
    (m : ℕ) (hm : 0 < m) :
    (packings (remove T x) (m-1)).card = ((packings T m).filter (x ∈ ·)).card := by
  have no (V : Finset (Square n)) (h : V ∈ packings (remove T x) (m-1)) : x ∉ V :=
    fun h' => (disjoint_iff.mp (mem_remove.mp ((mem_packings.mp h).1 h')).2).1 rfl
  refine card_bij' (fun V _ => insert x V) (fun V _ => V.erase x) ?_ ?_ ?_ ?_
  · intro V h
    obtain ⟨sub,sz,good⟩ := mem_packings.mp h
    have comp (y : Square n) (hy : y ∈ V) := mem_remove.mp (sub hy)
    refine mem_filter.mpr ⟨mem_packings.mpr ⟨insert_subset hx (fun y hy => (comp y hy).1),
      by rw [card_insert_of_notMem (no V h),sz]; omega,?_⟩,mem_insert_self _ _⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (ne rfl).elim
    · exact (comp b hb').2.symm
    · exact (comp a ha').2
    · exact good a ha' b hb' ne
  · intro V h
    obtain ⟨h,hx'⟩ := mem_filter.mp h
    obtain ⟨sub,sz,good⟩ := mem_packings.mp h
    refine mem_packings.mpr ⟨?_,by rw [card_erase_of_mem hx',sz],?_⟩
    · intro a ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      exact mem_remove.mpr ⟨sub ha,good a ha x hx' hne⟩
    · exact fun a ha b hb => good a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · exact fun V h => erase_insert (no V h)
  · exact fun _ h => insert_erase (mem_filter.mp h).2

theorem count_step (T : Finset (Square n)) (m : ℕ) (hm : 0 < m) :
    ∑ x ∈ T, count (remove T x) (m-1) = m * count T m := by
  have h : ∑ x ∈ T, (packings (remove T x) (m-1)).card = m * (packings T m).card := by
    calc
      _ = ∑ x ∈ T, ∑ V ∈ packings T m, if x ∈ V then 1 else 0 := by
        exact sum_congr rfl fun x hx => (packed_at x hx m hm).trans (card_filter _ _)
      _ = ∑ _V ∈ packings T m, m := by
        rw [sum_comm]
        apply sum_congr rfl
        intro V hV
        obtain ⟨sub,sz,_⟩ := mem_packings.mp hV
        rw [← card_filter]
        have he : T.filter (· ∈ V) = V := by ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
        rw [he,sz]
      _ = _ := by simp [mul_comm]
  unfold count
  exact_mod_cast h

/-- The diagonal predicate in the Left to Solve A000170 target. -/
abbrev Solutions (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i j : Fin n, i ≠ j →
    |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}

def graph (σ : Solutions n) : ↥(packings (univ : Finset (Square n)) n) :=
  ⟨univ.image (fun i => (i,σ.val i)),by
    refine mem_packings.mpr ⟨subset_univ _,?_,?_⟩
    · rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
      simp
    · intro a ha b hb ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact (permutationTest σ.val).mpr σ.property i j (fun h => ne (by rw [h]))⟩

theorem mem_graph (σ : Solutions n) (x : Square n) :
    x ∈ (graph σ).val ↔ σ.val x.1 = x.2 := by
  rcases x with ⟨i,j⟩; simp [graph]

theorem graph_bijective (n : ℕ) : Function.Bijective (graph (n := n)) := by
  constructor
  · intro σ τ he
    apply Subtype.ext
    apply Equiv.ext; intro i
    have h : (i,σ.val i) ∈ (graph σ).val := (mem_graph _ _).mpr rfl
    rw [he] at h
    exact ((mem_graph _ _).mp h).symm
  · intro V
    obtain ⟨_,sz,good⟩ := mem_packings.mp V.property
    have size : Fintype.card ↥V.val = Fintype.card (Fin n) := by simp [sz]
    let r : ↥V.val → Fin n := fun x => x.val.1
    let c : ↥V.val → Fin n := fun x => x.val.2
    have hr : Function.Bijective r := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact (disjoint_iff.mp (good _ x.property _ y.property ne)).1 he
    have hc : Function.Bijective c := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact (disjoint_iff.mp (good _ x.property _ y.property ne)).2.1 he
    let row := Equiv.ofBijective r hr
    let σ := row.symm.trans (Equiv.ofBijective c hc)
    have hmem (i : Fin n) : (i,σ i) ∈ V.val := by
      have hrow : (row.symm i).val.1 = i := row.apply_symm_apply _
      have hcell : (i,σ i) = (row.symm i).val := Prod.ext hrow.symm rfl
      rw [hcell]
      exact (row.symm i).property
    let τ : Solutions n := ⟨σ,(permutationTest σ).mp (by
      intro i j hne
      exact good _ (hmem i) _ (hmem j) (fun he => hne (congrArg Prod.fst he)))⟩
    refine ⟨τ,Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro x hx
      have he : x = (x.1,σ x.1) := Prod.ext rfl ((mem_graph τ x).mp hx).symm
      rw [he]
      exact hmem _
    · rw [(mem_packings.mp (graph τ).property).2.1,sz]

theorem count_univ (n : ℕ) :
    count (univ : Finset (Square n)) n =
      (Nat.card {σ : Equiv.Perm (Fin n) // ∀ i j : Fin n, i ≠ j →
        |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|} : ℝ) := by
  have he := Nat.card_congr (Equiv.ofBijective _ (graph_bijective n))
  rw [Nat.card_eq_fintype_card (α := ↥(packings (univ : Finset (Square n)) n)),
    Fintype.card_coe] at he
  exact congrArg Nat.cast he.symm

end QD.Queens
end
end PartCount

-- Bellman.lean
section PartBellman
/-! A finite Bellman inequality with a multiplicative loss budget. -/
noncomputable section
namespace QD
open Finset Real
variable {α : Type} {T : Finset α} {p d Y : α → ℝ} {a b m t₀ : ℝ}

def allowance (L U m : ℝ) := U*(1/L-1/m)

theorem allowance_step {U L : ℝ} (hu : 0 ≤ U) (hm : 1 < m) :
    U/m^2 ≤ allowance L U m - allowance L U (m-1) := by
  have hp : 0 < m := by linarith
  have hp' : 0 < m-1 := by linarith
  unfold allowance
  rw [← mul_sub, sub_sub_sub_cancel_left]
  field_simp
  linarith only [hu]

structure UpperStep (T : Finset α) (p Y : α → ℝ) (m a b : ℝ) : Prop where
  size : ∀ i ∈ T, |Y i| ≤ b/m
  drift : (∑ i ∈ T, p i * Y i) ≤ a/m^2

theorem UpperStep.mgf (S : UpperStep T p Y m a b) (prob : ∀ i ∈ T, 0 ≤ p i)
    (norm : ∑ i ∈ T, p i = 1) (hm : 0 < m) (hl : 0 ≤ t₀) (small : t₀*b ≤ m) :
    (∑ i ∈ T, p i * exp (t₀*Y i)) ≤ exp ((t₀*a+(t₀*b)^2)/m^2) := by
  have h (i) (hi : i ∈ T) : exp (t₀*Y i) ≤ (1+(t₀*b/m)^2) + t₀*Y i := by
    have hu : |t₀*Y i| ≤ t₀*b/m := by
      rw [abs_mul,abs_of_nonneg hl,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (S.size i hi) hl
    have hh := Real.abs_exp_sub_one_sub_id_le (hu.trans ((div_le_one hm).mpr small))
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hh'
    linarith only [(abs_le.mp hh).2,hh']
  refine le_trans (sum_le_sum (s:=T) fun i hi => mul_le_mul_of_nonneg_left (h i hi) (prob i hi)) ?_
  simp only [mul_add,sum_add_distrib,←sum_mul,norm,one_mul,mul_left_comm (p _) t₀,←mul_sum]
  have z := mul_le_mul_of_nonneg_left S.drift hl
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show (t₀*a+(t₀*b)^2)/m^2 = t₀*(a/m^2)+(t₀*b/m)^2 by ring]
  linarith only [z]

def charge (L U m x : ℝ) := exp (allowance L U m + x)

theorem UpperStep.charge_le (S : UpperStep T p Y m a b) (prob : ∀ i ∈ T, 0 ≤ p i)
    (norm : ∑ i ∈ T, p i = 1) (hm : 1 < m) (hl : 0 ≤ t₀) (small : t₀*b ≤ m)
    {U L x : ℝ} (hu : 0 ≤ U) (hU : t₀*a+(t₀*b)^2 ≤ U) :
    ∑ i ∈ T, p i * charge L U (m-1) (x+t₀*Y i) ≤ charge L U m x := by
  have hx (i : α) : p i * charge L U (m-1) (x+t₀*Y i) =
      charge L U (m-1) x * (p i * exp (t₀*Y i)) := by
    rw [charge, ← add_assoc, Real.exp_add, charge]
    ring
  simp_rw [hx]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (S.mgf prob norm (by linarith) hl small)
    (exp_pos _).le).trans ?_
  simp only [charge,← Real.exp_add,Real.exp_le_exp]
  linarith only [allowance_step (L:=L) hu hm, div_le_div_of_nonneg_right hU (sq_nonneg m)]

def reward (W P : ℝ) := exp (-W) * (max (1-P) 0)^2

lemma tangent (u t d : ℝ) (ht : 0 ≤ t) :
    2*t*(1-u)-t^2*exp (-d) ≤ exp d * (max (1-u) 0)^2 := by
  have h := sq_nonneg (exp d * max (1-u) 0 - t)
  have he := mul_le_mul_of_nonneg_left (le_max_left (1-u) (0:ℝ)) ht
  apply le_of_mul_le_mul_left _ (exp_pos d)
  rw [mul_sub,mul_left_comm (exp d) (t^2),← exp_add,add_neg_cancel,exp_zero]
  linarith only [h,mul_le_mul_of_nonneg_left he (exp_pos d).le]

/-- At each vertex the cost P can exceed one. This includes failed children.
No independence between the cost and log increments is needed. -/
theorem bellman {cost F : α → ℝ} {P W V : ℝ}
    (prob : ∀ i ∈ T, 0 ≤ p i) (norm : ∑ i ∈ T, p i = 1)
    (loss : ∑ i ∈ T, p i * exp (-d i) ≤ exp (W-V))
    (super : ∑ i ∈ T, p i * cost i ≤ P)
    (children : ∀ i ∈ T, reward V (cost i) ≤ F i) :
    reward W P ≤ ∑ i ∈ T, p i * (exp (d i) * F i) := by
  by_cases hp : 1 ≤ P
  · rw [reward,max_eq_right (by linarith : 1-P ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
    apply sum_nonneg
    intro i hi
    have h : 0 ≤ reward V (cost i) := mul_nonneg (exp_pos _).le (sq_nonneg _)
    exact mul_nonneg (prob i hi) (mul_nonneg (exp_pos _).le (h.trans (children i hi)))
  let t := 1-P
  have ht : 0 ≤ t := by unfold t; linarith
  have y (i : α) (hi : i ∈ T) :
      exp (-W) * (2*t*p i - 2*t*(p i*cost i) - t^2*exp (V-W)*(p i * exp (-d i))) ≤
        p i * (exp (d i)*F i) := by
    have h := tangent (cost i) t (d i + (W-V)) ht
    rw [neg_add,neg_sub,exp_add (-d i),exp_add (d i)] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (children i hi) (exp_pos _).le) (prob i hi))
    have b := mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos (-W)).le (prob i hi))
    rw [reward,show exp (-V) = exp (-W)*exp (W-V) by rw [←exp_add];congr 1;ring]
    linarith only [b]
  refine le_trans ?_ (sum_le_sum y)
  simp only [← mul_sum, sum_sub_distrib,norm]
  have h := mul_le_mul_of_nonneg_left loss (show 0 ≤ exp (V-W) from (exp_pos _).le)
  rw [← exp_add,show V-W+(W-V) = 0 by ring, exp_zero] at h
  rw [reward,max_eq_left (show 0 ≤ 1-P from ht)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have ht' : P = 1-t := by unfold t; ring
  rw [ht']
  rw [ht'] at super
  linarith only [mul_le_mul_of_nonneg_left super ht,mul_le_mul_of_nonneg_left h (sq_nonneg t)]
end QD
end
end PartBellman

-- Coordinates.lean
section PartCoordinates
/-! One-step control of the scaled axis logs in both directions and
    the diagonal log slacks in the downward direction. A label that
    dies on this step contributes zero, not the reset value of its log. -/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g z : ι → ℝ} {C γ K : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def coordDrift (C K : ℝ) : ℝ := errorCoeff K*C^2+8*K*C+3

def coord (g z : ι → ℝ) (N : ℕ) (i : ι) := z i + axisHalf g i * Real.log (N:ℝ)

def coordStep (g : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (i : ι) (σ : ℝ) (e : Finset ι) :=
  σ * frozen X i (axisHalf g i * Real.log ((N:ℝ)/(N-1:ℝ))) e

private theorem scaleLog {m : ℝ} (hm : 2 ≤ m) :
    |Real.log (m/(m-1))/2| ≤ 2/m ∧
    |1/(2*m) - Real.log (m/(m-1))/2| ≤ 1/m^2 := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < m/(m-1) by positivity)
  have hl := Real.log_le_sub_one_of_pos (show 0 < (m/(m-1))⁻¹ by positivity)
  rw [Real.log_inv, inv_div] at hl
  have h₁ : 1/m ≤ Real.log (m/(m-1)) := by
    have hu : (m-1)/m - 1 = -(1/m) := by field_simp; ring
    linarith
  have h₂ : Real.log (m/(m-1)) ≤ 1/(m-1) := by
    have hu : m/(m-1) - 1 = 1/(m-1) := by field_simp; ring
    linarith
  have h₃ : 1/(m-1) ≤ 2/m := by field_simp; linarith
  have h₄ : 1/(m-1) ≤ 1/m + 2/m^2 := by field_simp; nlinarith
  have hz : 0 < 1/m := by positivity
  have hz' : 0 < 1/m^2 := by positivity
  have hh : 1/(2*m) = (1/m)/2 := by ring
  rw [show 2/m^2 = 2*(1/m^2) by ring] at h₄
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem Regular.axisMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (active : |g i| = 1) :
    (∀ e ∈ S, |frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2) e| ≤ (8*K*C+2)/N) ∧
    |mean S p N (frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2))| ≤
      coordDrift C K/(N:ℝ)^2 := by
  have hn : 1 < N := by exact_mod_cast A.size
  have hb := scaleLog (m := (N:ℝ)) (by exact_mod_cast (show 2 ≤ N by omega))
  have hg : g i ≠ 0 := by intro h; simp [h] at active
  have hs : s i = 0 := (mul_eq_zero.mp (A.gauge i)).resolve_right hg
  obtain ⟨step,bias⟩ := A.frozenMean sgn out hk large i hb.1
  refine ⟨step,?_⟩
  rw [axisHalf,active,hs,show (1-0-1/2 : ℝ)/N = 1/(2*N:ℝ) by ring] at bias
  have h := (abs_sub_le _ _ 0).trans (add_le_add bias (by simpa using hb.2))
  rw [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  unfold coordDrift
  ring

theorem Regular.diagonalMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (diag : g i = 0) :
    (∀ e ∈ S, |frozen X i 0 e| ≤ (8*K*C+2)/N) ∧
    -(coordDrift C K/(N:ℝ)^2) ≤ mean S p N (frozen X i 0) := by
  obtain ⟨step,bias⟩ := A.frozenMean sgn out hk large i
    (show |(0:ℝ)| ≤ 2/N by rw [abs_zero]; positivity)
  refine ⟨step,?_⟩
  have hs : 0 ≤ 1-s i := by linarith only [A.bal i, (A.toParent.load_bounds i).1]
  have ht : 0 ≤ (1-s i)/N := div_nonneg hs (Nat.cast_nonneg _)
  have hb : (errorCoeff K*C^2+8*K*C+2)/(N:ℝ)^2 ≤ coordDrift C K/(N:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold coordDrift
    linarith
  simp only [axisHalf,diag,abs_zero,zero_div,sub_zero] at bias
  linarith only [hb,ht,(abs_le.mp bias).1]

/-- The signed observable has an upper drift bound. Taking σ = -1
    bounds the lower tail of the original coordinate. Only active axes
    also allow σ = 1. -/
theorem Regular.coordBound (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (σ : ℝ) (sign : σ = -1 ∨ (σ = 1 ∧ |g i| = 1)) :
    (∀ e ∈ S, |coordStep g X N i σ e| ≤ (8*K*C+2)/N) ∧
    mean S p N (coordStep g X N i σ) ≤ coordDrift C K/(N:ℝ)^2 := by
  rcases sgn i with diag|active
  · have hs : σ = -1 := sign.resolve_right (by simp [diag])
    obtain ⟨step,bias⟩ := A.diagonalMean sgn out hk large i diag
    have he : coordStep g X N i σ = fun e => -(frozen X i 0 e) := by
      ext e
      simp [coordStep,axisHalf,diag,hs]
    rw [he]
    constructor
    · simpa only [abs_neg] using step
    · simpa only [mean,mul_neg,sum_neg_distrib,neg_div,neg_neg] using neg_le_neg bias
  · obtain ⟨step,bias⟩ := A.axisMean sgn out hk large i active
    have he : coordStep g X N i σ =
        fun e => σ * frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2) e := by
      ext e
      rw [coordStep,axisHalf,active,one_div, inv_mul_eq_div]
    rw [he]
    rcases sign with rfl|⟨rfl,_⟩
    · constructor
      · simpa only [neg_one_mul, abs_neg] using step
      · simp only [mean,neg_one_mul,mul_neg,sum_neg_distrib,neg_div]
        exact neg_le.mpr (abs_le.mp bias).1
    · simpa only [one_mul] using And.intro step (abs_le.mp bias).2

/- On surviving labels take the genuine difference of scaled log
    coordinates. A death contributes zero instead of the log reset. -/
omit [Fintype ι] in
theorem coordStep_eq (g z : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (hn : 2 ≤ N)
    (i : ι) (σ : ℝ) (e : Finset ι) :
    coordStep g X N i σ e =
      if i ∈ e then 0 else
        σ * (coord (trim g e) (trim (z+X e) e) (N-1) i - coord g z N i) := by
  by_cases hi : i ∈ e
  · simp [coordStep,frozen,hi]
  · have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    have hq : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
    simp only [coordStep,coord,frozen,trim,axisHalf,if_neg hi,Pi.add_apply,Real.log_div hp.ne' hq.ne',
      Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one]
    ring

/- For a live diagonal, the unscaled log is precisely the log slack. -/
omit [Fintype ι] in
theorem slackStep_eq (g s : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (i : ι)
    (diag : g i = 0) (pos : 0 < s i) (σ : ℝ) (e : Finset ι) :
    coordStep g X N i σ e =
      if i ∈ e then 0 else
        σ * (Real.log (nextSlack s e (X e) i) - Real.log (s i)) := by
  by_cases hi : i ∈ e
  · simp [coordStep,frozen,hi]
  · simp [coordStep,frozen,nextSlack,axisHalf,diag,hi,Real.log_mul pos.ne' (Real.exp_pos _).ne']

end QD
end
end PartCoordinates

-- Columns.lean
section PartColumns
/-! Common columns of an ordinary queen support. For each column we
track the column label and four diagonal labels. A tracked object's
weight is the product of the current four diagonal slacks. -/

noncomputable section
namespace QD
open Finset Real

def dWeight {ι : Type} (s : ι → ℝ) (D : Finset ι) := ∏ i ∈ D, s i

theorem Parent.dWeight_bounds {ι : Type} [DecidableEq ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ} (A : Parent S p s g m ρ)
    (D : Finset ι) : 0 ≤ dWeight s D ∧ dWeight s D ≤ 1 := by
  refine ⟨prod_nonneg (fun i _ => A.slack i),prod_le_one₀ (fun i _ => A.slack i) ?_⟩
  intro i _
  linarith only [A.bal i,(A.load_bounds i).1]

theorem dWeight_next {ι : Type} [DecidableEq ι] (s h : ι → ℝ) {D e : Finset ι}
    (hd : Disjoint D e) :
    dWeight (nextSlack s e h) D = dWeight s D * exp (along h D) := by
  rw [dWeight,dWeight,along,Real.exp_sum,←prod_mul_distrib]
  exact prod_congr rfl fun i hi => if_neg (disjoint_left.mp hd hi)

namespace Queens
variable {n : ℕ} {a b : Fin n} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ}

def diags (a b j : Fin n) : Finset (Label n) :=
  {Sum.inr (.inl (diff (a,j))), Sum.inr (.inr (plus (a,j))),
   Sum.inr (.inl (diff (b,j))), Sum.inr (.inr (plus (b,j)))}

def commons (T : Finset (Square n)) (a b : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (a,j) ∈ T ∧ (b,j) ∈ T

@[simp] theorem mem_commons {j : Fin n} :
    j ∈ commons T a b ↔ (a,j) ∈ T ∧ (b,j) ∈ T := by simp [commons]

theorem diags_card (hab : a ≠ b) (j : Fin n) : (diags a b j).card = 4 := by
  have hd : diff (a,j) ≠ diff (b,j) := by
    intro h
    have e := (diff_eq_iff _ _).mp h
    simp only at e
    omega
  have hs : plus (a,j) ≠ plus (b,j) := by
    intro h
    have e := (plus_eq_iff _ _).mp h
    simp only at e
    omega
  simp [diags,hd,hs]

theorem diags_off (R U : Finset (Fin n)) (a b j : Fin n) :
    ∀ i ∈ diags a b j, i ∈ (rows R ∪ cols U)ᶜ := by
  intro i hi
  simp only [diags,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [rows,cols,rowTag,colTag]

theorem diags_signed (R U : Finset (Fin n)) (a b j : Fin n) :
    ∀ i ∈ diags a b j, signed R U i = 0 := by
  intro i hi
  have ho := mem_compl.mp (diags_off R U a b j i hi)
  simp only [mem_union,not_or] at ho
  simp [signed,ho.1,ho.2]

theorem col_not_diag (a b j : Fin n) : colTag j ∉ diags a b j := by
  simp [diags,colTag]

theorem col_active {j : Fin n} (hj : j ∈ U) (R : Finset (Fin n)) :
    signed R U (colTag j) = -1 := by
  simp [signed,colTag,rows,cols,rowTag,hj]

theorem Margins.commons_card (A : Margins T R U P s z C c δ κ) (a b : Fin n) :
    (commons T a b).card ≤ R.card := by
  have hu : commons T a b ⊆ U := fun _ hj => (A.mask _ (mem_commons.mp hj).1).2
  have hc := (axisCards A.regular.toParent (core A.mask P) (fun _ => rfl)).2
  rw [colsCard] at hc
  exact (card_le_card hu).trans_eq (by exact_mod_cast hc)

theorem Margins.dWeight_lower (A : Margins T R U P s z C c δ κ) (hab : a ≠ b) (j : Fin n) :
    δ^4 ≤ dWeight s (diags a b j) := by
  have hl : ∀ i ∈ diags a b j, δ ≤ s i :=
    fun i hi => (A.diag i (diags_off R U a b j i hi)).1
  have ht := prod_le_prod₀ (fun _ _ => A.floor.le) hl
  rw [prod_const,diags_card hab] at ht
  exact ht

lemma jointDisjoint (a b j : Fin n) (x : Square n) :
    Disjoint (insert (colTag j) (diags a b j)) (labels x) ↔
      j ≠ x.2 ∧ diff (a,j) ≠ diff x ∧ plus (a,j) ≠ plus x ∧
        diff (b,j) ≠ diff x ∧ plus (b,j) ≠ plus x := by
  simp [labels,diags,colTag,eq_comm]
  tauto

theorem commons_remove (T : Finset (Square n)) (x : Square n)
    (ha : a ≠ x.1) (hb : b ≠ x.1) :
    commons (remove T x) a b =
    (commons T a b).filter (fun j => Disjoint (insert (colTag j) (diags a b j)) (labels x)) := by
  ext j
  simp only [mem_filter,mem_commons,jointDisjoint,remove]
  tauto

private def diagStrike (V : Finset (Fin n)) (a : Fin n) (x : Square n) :=
  V.filter (fun j => diff (a,j) = diff x) ∪ V.filter (fun j => plus (a,j) = plus x)

private lemma twoStrikes (V : Finset (Fin n)) (a : Fin n) (x : Square n) :
    (diagStrike V a x).card ≤ 2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (show (V.filter (fun j => diff (a,j) = diff x)).card ≤ 1 from ?_)
    (show (V.filter (fun j => plus (a,j) = plus x)).card ≤ 1 from ?_)
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (diff_eq_iff (a,j) (a,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (plus_eq_iff (a,j) (a,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega

/-- This counts losses from a column label or one of four diagonals.
It ignores the deaths of the two test rows, even when either is the pivot. -/
theorem lostFive (V : Finset (Fin n)) (a b : Fin n) (x : Square n) :
    (V.filter (fun j => ¬ Disjoint (insert (colTag j) (diags a b j)) (labels x))).card ≤ 5 := by
  let B := insert x.2 (diagStrike V a x ∪ diagStrike V b x)
  have size : B.card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (twoStrikes V a x) (twoStrikes V b x))) 1)
  apply le_trans _ size
  apply card_le_card
  intro j hj
  simp only [mem_filter,jointDisjoint] at hj
  simp only [B,mem_insert,diagStrike,mem_union,mem_filter]
  tauto

end Queens
end QD
end
end PartColumns

-- Frame.lean
section PartFrame
/-! A residual position keeps its actual support and fitted data. -/
noncomputable section
namespace QD.Queens
open Finset Real
structure Frame (n : ℕ) where
  T : Finset (Square n)
  R : Finset (Fin n)
  U : Finset (Fin n)
  P : Finset (Label n) → ℝ
  s : Label n → ℝ
  z : Label n → ℝ

namespace Frame
variable {n : ℕ}
def m (f : Frame n) := f.R.card
def g (f : Frame n) := signed f.R f.U
def law (f : Frame n) (x : Square n) := f.P (labels x)/f.m
def fit (f : Frame n) := logF (support f.T) f.P f.s f.g f.z f.m
def child (f : Frame n) (X : Family n) (x : Square n) : Frame n :=
  ⟨remove f.T x,f.R.erase x.1,f.U.erase x.2,update f.P (X (labels x)),
    nextSlack f.s (labels x) (X (labels x)),trim (f.z+X (labels x)) (labels x)⟩
def atLevel (f : Frame n) (C c δ κ : ℝ) := Margins f.T f.R f.U f.P f.s f.z C c δ κ
def valid (f : Frame n) := ∃ C c δ κ, f.atLevel C c δ κ
def transition (f : Frame n) (C c δ κ : ℝ) (X W : Family n) :=
  Deletion f.T f.R f.U f.P f.s f.z C c δ κ X W
def delta (f : Frame n) (X : Family n) (x : Square n) := change f.T f.R f.U f.P f.s f.z X x

variable {f : Frame n} {C c δ κ : ℝ} {X W : Family n} {x : Square n}
theorem child_m (A : f.valid) (hx : x ∈ f.T) (X : Family n) : (f.child X x).m = f.m-1 := by
  obtain ⟨_,_,_,_,a⟩ := A
  exact (removeSizes (Margins.mask a) hx).1

theorem child_g (f : Frame n) (X : Family n) (x : Square n) :
    (f.child X x).g = trim f.g (labels x) := (trimSigned _ _ _).symm

theorem child_valid (D : f.transition C c δ κ X W) (hx : x ∈ f.T) :
    (f.child X x).valid :=
  ⟨2*C,c/4,min 1 (δ/2),κ/2,Deletion.child D x hx⟩

theorem parent_out (D : f.transition C c δ κ X W) :
    ∀ e ∈ support f.T, Outcome (support f.T) f.P f.s f.g f.z e f.m C (boardK C c δ κ)
      (X e) (W e) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact Deletion.outcome D x hx

theorem prob (D : f.transition C c δ κ X W) : ∀ i ∈ f.T, 0 ≤ f.law i :=
  fun i hi => (Deletion.positive D i hi).le

theorem norm (D : f.transition C c δ κ X W) : ∑ i ∈ f.T, f.law i = 1 :=
  Deletion.law D

theorem sum_support (f : Frame n) (F : Finset (Label n) → ℝ) :
    ∑ x ∈ f.T, f.law x * F (labels x) = mean (support f.T) f.P f.m F := by
  rw [mean,sumOver]
  simp only [law, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
end Frame
end QD.Queens
end
end PartFrame

-- Comparison.lean
section PartComparison
/-! The exact counting law and a local comparison for the ratio of
the true residual count to its balanced predictor. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ : ℝ} {X W : Family n}

def ratio (f : Frame n) := Queens.count f.T f.m / exp f.fit

theorem ratio_nonneg (f : Frame n) : 0 ≤ f.ratio :=
  div_nonneg (count_nonneg _ _) (exp_pos _).le

theorem mass_identity (A : f.valid) (X : Family n) :
    ∑ x ∈ f.T, f.law x * (exp (f.delta X x) * (f.child X x).ratio) = f.ratio := by
  obtain ⟨C,c,δ,κ,h⟩ := A
  have B : Margins f.T f.R f.U f.P f.s f.z C c δ κ := h
  have hn : 0 < f.m := lt_of_lt_of_le (by decide : 0 < 2) B.size
  have hm : 0 < (f.m:ℝ) := by exact_mod_cast hn
  have step (x : Square n) (hx : x ∈ f.T) :
      f.law x * (exp (f.delta X x) * (f.child X x).ratio) =
        Queens.count (remove f.T x) (f.m-1) * (1/((f.m:ℝ)*exp f.fit)) := by
    have pe : 0 < f.P (labels x) := by rw [B.logs x hx]; exact exp_pos _
    change f.law x * (exp ((f.child X x).fit-f.fit-log (f.P (labels x))) *
      (Queens.count (remove f.T x) (f.child X x).m / exp (f.child X x).fit)) = _
    rw [child_m ⟨C,c,δ,κ,h⟩ hx,law,exp_sub,exp_log pe,exp_sub]
    field_simp
  rw [sum_congr rfl step,←sum_mul,count_step _ _ hn,ratio]
  field_simp

def jumpD (C K : ℝ) := |uniformConstant C K| + |biasConstant C K|
def budgetD (C K : ℝ) := |uniformConstant C K| + (jumpD C K)^2

theorem deltaUpper (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W) :
    UpperStep f.T f.law (fun x => -f.delta X x) f.m
      |uniformConstant C (boardK C c δ κ)| (jumpD C (boardK C c δ κ)) := by
  let K := boardK C c δ κ
  have hm : 1 < (f.m:ℝ) := (Margins.regular A).size
  have hp : 0 < (f.m:ℝ) := by linarith
  constructor
  · intro x hx
    rw [abs_neg]
    have h := (abs_le.mp (Deletion.localError D x hx))
    have y := abs_le.mp (Deletion.localSize D x hx)
    let U := uniformConstant C K
    have u : U/(f.m:ℝ)^2 ≤ |U|/f.m := by
      exact (div_le_div_of_nonneg_right (le_abs_self U) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hp (by nlinarith only [hm]))
    have v := div_le_div_of_nonneg_right (le_abs_self (biasConstant C K)) hp.le
    unfold delta
    have a1 := div_nonneg (abs_nonneg U) hp.le
    have a2 := div_nonneg (abs_nonneg (biasConstant C K)) hp.le
    rw [jumpD,add_div,abs_le]
    unfold U at u a1
    unfold K at u v a1 a2
    unfold m at u v a1 a2 ⊢
    constructor <;> linarith only [h,y,u,v,a1,a2]
  · have h : |∑ x ∈ f.T, f.law x * f.delta X x| ≤ uniformConstant C K/(2*(f.m:ℝ)^2) :=
      Deletion.expected D
    simp only [mul_neg,sum_neg_distrib]
    refine (neg_le_abs _).trans (h.trans ?_)
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [sq_nonneg (f.m:ℝ)]))

theorem compare (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (small : jumpD C (boardK C c δ κ) ≤ f.m)
    (L τ : ℝ) (cost : Frame n → ℝ)
    (super : ∑ x ∈ f.T, f.law x * cost (f.child X x) ≤ cost f)
    (children : ∀ x ∈ f.T, reward (τ+allowance L (budgetD C (boardK C c δ κ)) ((f.m:ℝ)-1))
      (cost (f.child X x)) ≤ (f.child X x).ratio) :
    reward (τ+allowance L (budgetD C (boardK C c δ κ)) f.m) (cost f) ≤ f.ratio := by
  have hm : 1 < (f.m:ℝ) := (Margins.regular A).size
  have h := (deltaUpper A D).mgf (prob D) (norm D) (by linarith only [hm]) zero_le_one
    (by simpa only [one_mul] using small)
  simp only [one_mul] at h
  rw [← mass_identity ⟨C,c,δ,κ,A⟩ X]
  refine bellman (prob D) (norm D) ?_ super children
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [add_sub_add_left_eq_sub]
  exact allowance_step (show 0 ≤ budgetD C (boardK C c δ κ) by unfold budgetD; positivity) hm

end QD.Queens.Frame
end
end PartComparison

-- Witness.lean
section PartWitness
/-!
One-sided control of a common column. A witness has one column and four
distinct diagonals. Its multiplier is zero on a hit, and on survival is the
product of the four diagonal slack ratios. The loss is bounded using the
number of hits, so a union bound suffices even for multiple hits.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {p : Finset ι → ℝ}
    {s g z : ι → ℝ} {C γ K : ℝ} {N : ℕ} {X W : Finset ι → ι → ℝ}

def survFactor (D : Finset ι) (j : ι) (X : Finset ι → ι → ℝ) (e : Finset ι) :=
  if Disjoint (insert j D) e then exp (along (X e) D) else 0

def witnessConstant (C K : ℝ) := 4 * errorCoeff K * C^2 + 160*K*C

/-- The expected hit count before division by the mass of the parent. -/
theorem witness_hits (S : Board ι) (p : Finset ι → ℝ) (F : Finset ι) :
    ∑ e ∈ S, p e * along (chi e) F = ∑ i ∈ F, load S p i := by
  simp only [along, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [load, star, sum_filter, chi, mul_ite]

private theorem factor_point {D e : Finset ι} {j : ι} {r δ : ℝ}
    (hd : D.card = 4) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hw : ∀ i, |W e i| ≤ r) (he : ∀ i, |X e i - W e i| ≤ δ) :
    1 + along (W e) D ≤
      survFactor D j X e + 4*δ + (1+4*r) * along (chi e) (insert j D) := by
  rw [chi_along]
  by_cases live : Disjoint (insert j D) e
  · have hdiff : |along (X e) D - along (W e) D| ≤ 4*δ := by
      simpa only [along, sum_sub_distrib] using
        bound_along (x:=fun i => X e i - W e i) hd he
    rw [survFactor, if_pos live, disjoint_iff_inter_eq_empty.mp live, card_empty, Nat.cast_zero]
    linarith only [(abs_le.mp hdiff).1, add_one_le_exp (along (X e) D)]
  · have hcnt : (1:ℝ) ≤ ((insert j D ∩ e).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (insert j D ∩ e).card from
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp live))
    rw [survFactor, if_neg live]
    have hmul := mul_le_mul_of_nonneg_left hcnt (show 0 ≤ 1 + 4*r by positivity)
    linarith only [hmul, hδ, (abs_le.mp (bound_along hd hw)).2]

variable [Fintype ι]

theorem Regular.survStep (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (D : Finset ι) (j : ι) (hd : D.card = 4) (e : Finset ι) (he : e ∈ S) :
    (Disjoint (insert j D) e → |survFactor D j X e - 1| ≤ 8*(8*K*(C/N))) ∧
    (¬ Disjoint (insert j D) e → survFactor D j X e = 0) := by
  refine ⟨fun live => ?_, fun hit => if_neg hit⟩
  have hb := (A.parameters large hk).2.2.1
  have ht := bound_along hd (out e he).step.small
  rw [survFactor, if_pos live]
  exact (abs_exp_sub_one_le (by linarith : |along (X e) D| ≤ 1)).trans
    (by linarith only [ht])

theorem Regular.witness_response (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (D : Finset ι) (hgD : ∀ i ∈ D, g i = 0) :
    ∑ e ∈ S, p e * along (W e) D = ∑ i ∈ D, load S p i := by
  simp only [along, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have resp := congrFun (A.response_sum sgn W (fun b hb => (out b hb).step.response)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_sub,
    sum_sub_distrib, axisHalf, hgD i hi, abs_zero, zero_div] at resp
  have heq : ∑ b ∈ S, p b * chi b i = load S p i := by
    simp [load, star, sum_filter, chi, mul_ite]
  linarith only [resp, heq]

/-- The diagonal contribution cancels to first order. Only the column
loss 1/N remains, up to a dimension-free O(1/N²) one-sided error. -/
theorem Regular.survMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (D : Finset ι) (j : ι) (hd : D.card = 4) (hj : j ∉ D)
    (hgj : g j ≠ 0) (hgD : ∀ i ∈ D, g i = 0) :
    1 - 1/(N:ℝ) - witnessConstant C K/(N:ℝ)^2 ≤ mean S p N (survFactor D j X) := by
  let r := 8*K*(C/N)
  let δ := errorCoeff K * (C/N)^2
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hc : 0 < C := by linarith only [A.cap]
  have hK := (A.parameters large hk).1
  have hr : 0 ≤ r := by unfold r; positivity
  have hδ : 0 ≤ δ := by unfold δ errorCoeff; positivity
  have hj1 : load S p j = 1 := by
    have h₀ := (mul_eq_zero.mp (A.gauge j)).resolve_right hgj
    linarith only [h₀, A.bal j]
  have sumD : ∑ i ∈ D, load S p i ≤ 4 := by
    have ht := sum_le_card_nsmul D (load S p) 1 (fun i _ => (A.toParent.load_bounds i).2)
    simpa [hd] using ht
  have point (e : Finset ι) (he : e ∈ S) :
      p e + p e * along (W e) D ≤
      p e * survFactor D j X e + p e * (4*δ) +
      (1+4*r) * (p e * along (chi e) (insert j D)) := by
    have H := factor_point (X:=X) (W:=W) (j:=j) hd hr hδ
      (out e he).step.linear (out e he).step.error
    linarith only [mul_le_mul_of_nonneg_left H (A.weights e he).1]
  have HH := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    A.total, A.witness_response sgn out D hgD, witness_hits, sum_insert hj, hj1] at HH
  have hl : (N:ℝ) - 1 - (4*N*δ + 20*r) ≤ ∑ e ∈ S, p e * survFactor D j X e := by
    linarith only [HH, mul_le_mul_of_nonneg_left sumD hr]
  rw [mean, le_div_iff₀ hm]
  apply le_trans _ hl
  apply le_of_eq
  unfold witnessConstant δ r
  field_simp
  ring
end QD
end
end PartWitness

-- Aggregate.lean
section PartAggregate
/-! Common-column weight on a residual ordinary chessboard. The proxy post
uses the original test rows also when they die on the next step. For two
surviving test rows it is exactly the overlap on the child. -/
noncomputable section
namespace QD.Queens
open Finset Real
variable {n : ℕ} {a b : Fin n} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ} {X W : Family n}

def overlap (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ) (a b : Fin n) :=
  (∑ j ∈ commons T a b, dWeight s (diags a b j)) / (N : ℝ)

def post (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ) (a b : Fin n)
    (X : Family n) (x : Square n) :=
  (∑ j ∈ commons T a b, dWeight s (diags a b j) *
    survFactor (diags a b j) (colTag j) X (labels x)) / ((N:ℝ)-1)

def overlapDrift (C K : ℝ) := 2*witnessConstant C K
def overlapJump (C K : ℝ) := 12 + 128*K*C

theorem post_eq (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ)
    (X : Family n) (x : Square n) (ha : a ≠ x.1) (hb : b ≠ x.1) (hN : 1 ≤ N) :
    post T s N a b X x =
      overlap (remove T x) (nextSlack s (labels x) (X (labels x))) (N-1) a b := by
  rw [overlap, post, commons_remove _ _ ha hb, Nat.cast_sub hN, Nat.cast_one, sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hd : Disjoint (insert (colTag j) (diags a b j)) (labels x)
  · rw [survFactor, if_pos hd, if_pos hd]
    exact (dWeight_next s (X (labels x)) (disjoint_left.mpr
      fun _ hi => disjoint_left.mp hd (mem_insert_of_mem hi))).symm
  · rw [survFactor, if_neg hd, if_neg hd, mul_zero]

theorem Margins.overlap_bounds (A : Margins T R U P s z C c δ κ) (hab : a ≠ b) :
    0 ≤ QD.Queens.overlap T s R.card a b ∧
    QD.Queens.overlap T s R.card a b ≤ (commons T a b).card / (R.card:ℝ) ∧
    δ^4 * ((commons T a b).card / (R.card:ℝ)) ≤ QD.Queens.overlap T s R.card a b := by
  have B := A.regular.toParent
  have hm : 0 ≤ (R.card:ℝ) := Nat.cast_nonneg _
  unfold QD.Queens.overlap
  refine ⟨div_nonneg (sum_nonneg fun j _ => (B.dWeight_bounds _).1) hm, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hm
    simpa using sum_le_card_nsmul (commons T a b) (fun j => dWeight s (diags a b j))
      1 (fun j _ => (B.dWeight_bounds _).2)
  · rw [← mul_div_assoc, mul_comm (δ^4)]
    apply div_le_div_of_nonneg_right _ hm
    simpa using sum_le_sum (s:=commons T a b) (fun j _ => A.dWeight_lower hab j)

private lemma aggregate_outcomes (L : Deletion T R U P s z C c δ κ X W) :
    ∀ e ∈ support T, Outcome (support T) P s (signed R U) z e R.card
      C (boardK C c δ κ) (X e) (W e) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact L.outcome x hx

private lemma aggregate_jump {m y z k : ℝ} (hm : 2 ≤ m)
    (h₁ : 0 ≤ y/m) (h₂ : y/m ≤ 1) (h₃ : |y-z| ≤ k) :
    |y/m - z/(m-1)| ≤ (2+2*k)/m := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have hk : 0 ≤ k := (abs_nonneg _).trans h₃
  have eq : y/m - z/(m-1) = ((y-z) - y/m)/(m-1) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos hq]
  calc
    _ ≤ (k + 1)/(m-1) := div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add h₃ ((abs_of_nonneg h₁).trans_le h₂))) hq.le
    _ ≤ _ := by
      field_simp
      nlinarith

theorem Margins.overlap_jump (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b) (x : Square n) (hx : x ∈ T) :
    |QD.Queens.overlap T s R.card a b - post T s R.card a b X x| ≤
      overlapJump C (boardK C c δ κ) / R.card := by
  let K := boardK C c δ κ
  let m := (R.card:ℝ)
  let r := 8*K*(C/m)
  let J := commons T a b
  let wt := fun j => dWeight s (diags a b j)
  let live := fun j => Disjoint (insert (colTag j) (diags a b j)) (labels x)
  let Z := fun j => survFactor (diags a b j) (colTag j) X (labels x)
  have size : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hm : 0 < m := by linarith
  have B := A.regular
  have big₁ := (max_le_iff.mp large).1
  have hk : 0 < K := (B.parameters big₁ rfl).1
  have hc : 0 < C := by linarith [A.caps]
  have hr : 0 ≤ r := by unfold r; positivity
  have hcard : (J.card:ℝ) ≤ m := by unfold J m; exact_mod_cast A.commons_card a b
  have pt (j) (_ : j ∈ J) :
      |wt j - wt j * Z j| ≤ 8*r + (if ¬ live j then (1:ℝ) else 0) := by
    have H := B.survStep (aggregate_outcomes L) rfl big₁ (diags a b j) (colTag j)
      (diags_card hab j) (labels x) (mem_image_of_mem _ hx)
    have hw : 0 ≤ wt j ∧ wt j ≤ 1 := B.toParent.dWeight_bounds _
    by_cases hj : live j
    · rw [if_neg (not_not.mpr hj), add_zero, abs_sub_comm, ← mul_sub_one, abs_mul,
        abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (H.1 hj)
    · rw [if_pos hj, show Z j = 0 from H.2 hj, mul_zero, sub_zero, abs_of_nonneg hw.1]
      linarith only [hr,hw.2]
  have jump : |(∑ j ∈ J, wt j) - ∑ j ∈ J, wt j * Z j| ≤ 5 + 64*K*C := by
    rw [← sum_sub_distrib]
    apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)).trans
    have lost : ((J.filter (fun j => ¬ live j)).card:ℝ) ≤ 5 := by
      unfold live
      exact_mod_cast lostFive J a b x
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have eq : m * (8*r) = 64*K*C := by unfold r; field_simp; norm_num
    linarith only [lost,eq,mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*r)]
  obtain ⟨hl,hu,_⟩ := A.overlap_bounds hab
  have hu' := hu.trans ((div_le_iff₀ hm).mpr (by rw [one_mul]; exact hcard) : (J.card:ℝ)/m ≤ 1)
  apply (aggregate_jump size hl hu' jump).trans
  unfold overlapJump K m
  exact le_of_eq (by ring)

private lemma aggregate_mean {m y z k : ℝ} (hm : 2 ≤ m)
    (hy : y ≤ m) (hk : 0 ≤ k) (h : (1-1/m-k/m^2)*y ≤ z) :
    y/m - z/(m-1) ≤ (2*k)/m^2 := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have eq : y/m*(m-1) = (1-1/m)*y := by field_simp
  have hc : k/m^2*y ≤ (2*k)/m^2*(m-1) := by
    rw [show (2*k)/m^2*(m-1) = k/m^2*(2*(m-1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sub_le_comm, le_div_iff₀ hq]
  linarith only [h,eq,hc]

theorem Margins.overlap_step (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b) :
    UpperStep T (fun x => P (labels x)/R.card)
      (fun x => QD.Queens.overlap T s R.card a b - post T s R.card a b X x) R.card
      (overlapDrift C (boardK C c δ κ)) (overlapJump C (boardK C c δ κ)) := by
  refine ⟨A.overlap_jump large L hab, ?_⟩
  let K := boardK C c δ κ
  let m := (R.card:ℝ)
  let J := commons T a b
  let wt := fun j => dWeight s (diags a b j)
  let Z := fun j => survFactor (diags a b j) (colTag j) X
  let prob := fun x => P (labels x) / m
  let k := witnessConstant C K
  let base := 1 - 1/m - k/m^2
  have size : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hm : 0 < m := by linarith
  have B := A.regular
  have big₁ := (max_le_iff.mp large).1
  have hk : 0 < K := (B.parameters big₁ rfl).1
  have hc : 0 < C := by linarith [A.caps]
  have hk₀ : 0 ≤ k := by unfold k witnessConstant errorCoeff; positivity
  have hcard : (J.card:ℝ) ≤ m := by unfold J m; exact_mod_cast A.commons_card a b
  have hwt : ∑ j ∈ J, wt j ≤ m := by
    apply le_trans _ hcard
    simpa using sum_le_card_nsmul J wt 1 (fun j _ => (B.toParent.dWeight_bounds _).2)
  have col (j : Fin n) (hj : j ∈ J) : base ≤ ∑ x ∈ T, prob x * Z j (labels x) := by
    have hu := (A.mask _ (mem_commons.mp hj).1).2
    have hg : signed R U (colTag j) ≠ 0 := by rw [col_active hu R]; norm_num
    have aux := B.survMean (signedValues R U) (aggregate_outcomes L) rfl big₁
      (diags a b j) (colTag j) (diags_card hab j) (col_not_diag a b j) hg
      (diags_signed R U a b j)
    apply aux.trans_eq
    rw [mean, sumOver]
    unfold prob m Z
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have raw : base * (∑ j ∈ J, wt j) ≤
      ∑ x ∈ T, prob x * ∑ j ∈ J, wt j * Z j (labels x) := by
    simp only [mul_sum]
    rw [sum_comm (s:=T)]
    apply sum_le_sum
    intro j hj
    have hw : 0 ≤ wt j := (B.toParent.dWeight_bounds _).1
    rw [mul_comm base]
    apply (mul_le_mul_of_nonneg_left (col j hj) hw).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have law : ∑ x ∈ T, prob x = 1 := L.law
  change (∑ x ∈ T, prob x * ((∑ j ∈ J, wt j) / m -
    (∑ j ∈ J, wt j * Z j (labels x))/(m-1))) ≤ (2*k)/m^2
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, law, one_mul]
  simp only [← mul_div_assoc]
  have hsum (f : Square n → ℝ) :
      ∑ x ∈ T, f x / (m-1) = (∑ x ∈ T, f x)/(m-1) := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hsum]
  exact aggregate_mean size hwt hk₀ raw

theorem Margins.overlap_charge (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b)
    (floor : ℝ) {lam budget cutoff : ℝ} (hl : 0 ≤ lam)
    (small : lam * overlapJump C (boardK C c δ κ) ≤ R.card)
    (hu : 0 ≤ budget)
    (hU : lam * overlapDrift C (boardK C c δ κ) +
      (lam * overlapJump C (boardK C c δ κ))^2 ≤ budget) :
    (∑ x ∈ T, P (labels x)/R.card *
       charge cutoff budget ((R.card:ℝ)-1) (lam * (floor - post T s R.card a b X x))) ≤
      charge cutoff budget R.card (lam * (floor - QD.Queens.overlap T s R.card a b)) := by
  have H := (A.overlap_step large L hab).charge_le
    (L:=cutoff) (x:=lam * (floor - QD.Queens.overlap T s R.card a b))
    (fun x hx => (L.positive x hx).le) L.law A.regular.size hl small hu hU
  refine le_trans (le_of_eq ?_) H
  refine sum_congr rfl fun x _ => ?_
  congr 2
  ring

end QD.Queens
end
end PartAggregate

-- PairCosts.lean
section PartPairCosts
/-! Exponential charges for the common columns of distinct active rows.
The charge disappears once either row has been deleted. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ L b V : ℝ} {X W : Family n}

def pairCost (f : Frame n) (L κ b V : ℝ) (i j : Fin n) :=
  if i ∈ f.R ∧ j ∈ f.R ∧ i ≠ j then
    charge L V f.m (b*(κ - overlap f.T f.s f.m i j))
  else 0

def pairsCost (f : Frame n) (L κ b V : ℝ) := ∑ i, ∑ j, f.pairCost L κ b V i j

lemma pair_nn (f : Frame n) (i j : Fin n) : 0 ≤ f.pairCost L κ b V i j := by
  unfold pairCost
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma pairs_nn (f : Frame n) : 0 ≤ f.pairsCost L κ b V :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => pair_nn f i j

theorem pair_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b * overlapJump C (boardK C c δ κ) ≤ f.m) (hv : 0 ≤ V)
    (budget : b * overlapDrift C (boardK C c δ κ) + (b * overlapJump C (boardK C c δ κ))^2 ≤ V)
    (L : ℝ) (i j : Fin n) :
    ∑ x ∈ f.T, f.law x * (f.child X x).pairCost L κ b V i j ≤ f.pairCost L κ b V i j := by
  by_cases active : i ∈ f.R ∧ j ∈ f.R ∧ i ≠ j
  · rw [pairCost, if_pos active]
    have H := Margins.overlap_charge A large D active.2.2 κ (cutoff:=L) hb small hv budget
    refine le_trans (sum_le_sum ?_) H
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (prob D x hx)
    rw [pairCost]
    split
    next hc =>
      have hi : i ≠ x.1 := (mem_erase.mp hc.1).1
      have hj : j ≠ x.1 := (mem_erase.mp hc.2.1).1
      have hn : 2 ≤ f.m := Margins.size A
      have hm : 1 ≤ f.m := by omega
      change charge L V (f.child X x).m
        (b*(κ - overlap (f.child X x).T (f.child X x).s (f.child X x).m i j)) ≤
        charge L V ((f.m:ℝ)-1) (b*(κ - post f.T f.s f.m i j X x))
      rw [child_m ⟨C,c,δ,κ,A⟩ hx, Nat.cast_sub hm, Nat.cast_one, post_eq _ _ _ _ _ hi hj hm]
      exact le_rfl
    next => exact (exp_pos _).le
  · rw [pairCost, if_neg active]
    apply sum_nonpos
    intro x _
    have dead : ¬ (i ∈ (f.child X x).R ∧ j ∈ (f.child X x).R ∧ i ≠ j) := by
      intro h
      exact active ⟨(mem_erase.mp h.1).2,(mem_erase.mp h.2.1).2,h.2.2⟩
    rw [pairCost, if_neg dead, mul_zero]

theorem pairs_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b * overlapJump C (boardK C c δ κ) ≤ f.m) (hv : 0 ≤ V)
    (budget : b * overlapDrift C (boardK C c δ κ) + (b * overlapJump C (boardK C c δ κ))^2 ≤ V)
    (L : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).pairsCost L κ b V ≤ f.pairsCost L κ b V := by
  simp only [pairsCost,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => pair_step A D large hb small hv budget L i j

theorem pairs_of_cost (A : f.valid) (htL : 0 < L) (hl : L ≤ f.m)
    (hb : 0 ≤ b) (hv : 0 ≤ V) (h : f.pairsCost L κ b V < 1) :
    ∀ i ∈ f.R, ∀ j ∈ f.R, i ≠ j → κ * f.m ≤ ((commons f.T i j).card : ℝ) := by
  intro i hi j hj hij
  have hp : f.pairCost L κ b V i j < 1 := by
    apply lt_of_le_of_lt _ h
    apply le_trans (single_le_sum (f:=fun a => f.pairCost L κ b V i a)
      (fun a _ => pair_nn f i a) (mem_univ j))
    exact single_le_sum (f:=fun a => ∑ y, f.pairCost L κ b V a y)
      (fun a _ => sum_nonneg fun y _ => pair_nn f a y) (mem_univ i)
  rw [pairCost, if_pos ⟨hi,hj,hij⟩, charge, exp_lt_one_iff] at hp
  have hall : 0 ≤ allowance L V f.m :=
    mul_nonneg hv (sub_nonneg.mpr (one_div_le_one_div_of_le htL hl))
  have hk : κ ≤ overlap f.T f.s f.m i j := by
    by_contra! hgt
    have hn := mul_nonneg hb (sub_nonneg.mpr hgt.le)
    linarith only [hp,hn,hall]
  obtain ⟨_,_,_,_,a⟩ := A
  have hm := htL.trans_le hl
  apply (le_div_iff₀ hm).mp
  exact hk.trans (Margins.overlap_bounds a hij).2.1

theorem pairs_initial {C₀ c₀ δ₀ κ₀ : ℝ} (A : f.atLevel C₀ c₀ δ₀ κ₀)
    (full : f.T = univ) (size : f.m = n) (hb : 0 ≤ b) (hv : 0 ≤ V) :
    f.pairsCost L κ b V ≤ (n:ℝ)^2 * exp (V/L + b*(κ-δ₀^4)) := by
  have hm : 0 < (f.m:ℝ) := by
    have hh : 1 < (f.m:ℝ) := (Margins.regular A).size
    linarith
  have hallow : allowance L V f.m ≤ V/L := by
    have h₀ : 0 ≤ V*(1/(f.m:ℝ)) := by positivity
    rw [allowance, mul_sub, ← mul_div_assoc, mul_one]
    exact sub_le_self _ h₀
  have point (i j : Fin n) :
      f.pairCost L κ b V i j ≤ exp (V/L + b*(κ-δ₀^4)) := by
    unfold pairCost
    split
    next hc =>
      have he : (commons f.T i j).card = f.R.card := by
        change _ = f.m
        rw [size, full]
        simp [commons]
      have h₀ : δ₀^4 ≤ overlap f.T f.s f.m i j := by
        have h₁ := (Margins.overlap_bounds A hc.2.2).2.2
        rw [he, div_self (show (f.R.card:ℝ) ≠ 0 from hm.ne'), mul_one] at h₁
        exact h₁
      rw [charge, exp_le_exp]
      exact add_le_add hallow (mul_le_mul_of_nonneg_left (sub_le_sub_left h₀ κ) hb)
    next => exact (exp_pos _).le
  have hs := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => point i j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [sq, mul_assoc]
  exact hs
end QD.Queens.Frame
end
end PartPairCosts

-- Shape.lean
section PartShape
/-! Recover usable regularity from log coordinates and distinct-row
overlap. The complement includes all inactive labels as well as diagonals. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {t κ : ℝ}

def bounds (f : Frame n) (t : ℝ) :=
  ∀ i, |coord f.g f.z f.m i| ≤ t

theorem off_axes (f : Frame n) (i : Label n) :
    f.g i = 0 ↔ i ∈ (rows f.R ∪ cols f.U)ᶜ := by
  by_cases hr : i ∈ rows f.R
  · have hc : i ∉ cols f.U := disjoint_left.mp (axisDisjoint _ _) hr
    simp [g,signed,hr,hc]
  · by_cases hc : i ∈ cols f.U <;> simp [g,signed,hr,hc]

theorem coord_nonpos (A : f.valid) (i : Label n) (hi : f.g i = 0) :
    coord f.g f.z f.m i ≤ 0 := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  simp only [coord,axisHalf,hi,abs_zero,zero_div,zero_mul,add_zero]
  rw [← Real.exp_le_one_iff,← (a.diag i ((f.off_axes i).mp hi)).2]
  linarith only [a.bal i,(a.regular.toParent.load_bounds i).1]

theorem along_coord (A : f.valid) (x : Square n) (hx : x ∈ f.T) :
    along (coord f.g f.z f.m) (labels x) = along f.z (labels x) + log (f.m : ℝ) := by
  obtain ⟨_,_,_,_,a⟩ := A
  have hc : ∑ i ∈ labels x, |f.g i| = 2 :=
    axesCount (Margins.mask a) _ (mem_image_of_mem labels hx)
  simp only [along,coord,axisHalf,div_eq_mul_inv,sum_add_distrib,← sum_mul,hc]
  ring

theorem bounded_weights (A : f.valid) (B : f.bounds t) (x : Square n) (hx : x ∈ f.T) :
    exp (-(4*t))/f.m ≤ f.P (labels x) ∧ f.P (labels x) ≤ exp (4*t)/f.m := by
  have h : |along (coord f.g f.z f.m) (labels x)| ≤ 4*t := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ labels x, t := sum_le_sum (fun i _ => B i)
      _ = 4*t := by simp
  rw [along_coord A x hx,abs_le] at h
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have hm : 0 < (f.m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) a.size)
  rw [a.logs x hx,← exp_log hm,← exp_sub,← exp_sub,exp_le_exp,exp_le_exp]
  constructor <;> linarith only [h]

theorem atLevel_of_bounds (A : f.valid) (B : f.bounds t) (ht : 0 < t)
    (pairs : ∀ i ∈ f.R, ∀ j ∈ f.R, i ≠ j → κ * f.m ≤ ((commons f.T i j).card:ℝ))
    (hk : 0 < κ) :
    f.atLevel (Real.exp (4*t)) (Real.exp (-(4*t))) (Real.exp (-t)) κ := by
  have hw := bounded_weights A B
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  refine ⟨a.mask,a.size,one_le_exp_iff.mpr (by positivity),exp_pos _,exp_pos _,hk,
    a.bal,a.axis,?_,a.logs,hw,?_⟩
  · intro i hi
    have hs := (a.diag i hi).2
    have hg := (f.off_axes i).mpr hi
    refine ⟨?_,hs⟩
    rw [hs,exp_le_exp]
    simpa [coord,axisHalf,hg] using (abs_le.mp (B i)).1
  · intro i hi j hj
    have sz : κ * f.m ≤ ((commons f.T i j).card:ℝ) := by
      by_cases he : i = j
      · subst j
        have other : ∃ k ∈ f.R, i ≠ k := by
          obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp a.size
          by_cases h : i = x
          · exact ⟨y,hy,h.symm ▸ ne⟩
          · exact ⟨x,hx,h⟩
        obtain ⟨k,hk',ne⟩ := other
        have sub : commons f.T i k ⊆ commons f.T i i := by
          intro c hc
          exact mem_commons.mpr ⟨(mem_commons.mp hc).1,(mem_commons.mp hc).1⟩
        exact (pairs i hi k hk' ne).trans (Nat.cast_le.mpr (card_le_card sub))
      · exact pairs i hi j hj he
    exact ⟨commons f.T i j,fun _ h => (a.mask _ (mem_commons.mp h).1).2,
      sz,fun _ h => mem_commons.mp h⟩

end QD.Queens.Frame
end
end PartShape

-- Level.lean
section PartLevel
/-! A coordinate disappears from the sum when its last incident square
disappears. Both tails are needed on the axes, only the lower tail elsewhere. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ L t b V : ℝ} {X W : Family n}

def watch (f : Frame n) (i : Label n) (σ : ℝ) :=
  (∃ x ∈ f.T, i ∈ labels x) ∧ (σ = -1 ∨ (σ = 1 ∧ |f.g i| = 1))

open scoped Classical in
def levelCost (f : Frame n) (L t b V : ℝ) (i : Label n) (σ : ℝ) :=
  if f.watch i σ then charge L V f.m (b*(σ*coord f.g f.z f.m i-t)) else 0

def levels (f : Frame n) (L t b V : ℝ) :=
  ∑ i, (f.levelCost L t b V i (-1) + f.levelCost L t b V i 1)

lemma level_nn (f : Frame n) (i : Label n) (σ : ℝ) : 0 ≤ f.levelCost L t b V i σ := by
  unfold levelCost
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma levels_nn (f : Frame n) : 0 ≤ f.levels L t b V :=
  sum_nonneg fun i _ => add_nonneg (level_nn f i _) (level_nn f i _)

lemma watch_child (f : Frame n) (X : Family n) (x : Square n) (i : Label n) (σ : ℝ)
    (h : (f.child X x).watch i σ) : f.watch i σ ∧ i ∉ labels x := by
  obtain ⟨⟨y,hy,hi⟩,hσ⟩ := h
  have hh : labels y ∈ kept (support f.T) (labels x) := by
    rw [delete]
    exact mem_image_of_mem _ hy
  have ne := disjoint_left.mp (mem_filter.mp hh).2 hi
  rw [child_g,trim,if_neg ne] at hσ
  exact ⟨⟨⟨y,(mem_filter.mp hy).1,hi⟩,hσ⟩,ne⟩

theorem level_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b*(8*boardK C c δ κ*C+2) ≤ f.m) (hv : 0 ≤ V)
    (budget : b*coordDrift C (boardK C c δ κ) + (b*(8*boardK C c δ κ*C+2))^2 ≤ V)
    (L t : ℝ) (i : Label n) (σ : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).levelCost L t b V i σ ≤ f.levelCost L t b V i σ := by
  classical
  by_cases hw : f.watch i σ
  · have R := Margins.regular A
    have hm : 1 < (f.m:ℝ) := R.size
    let Y := fun x => coordStep f.g X f.m i σ (labels x)
    have S : UpperStep f.T f.law Y f.m (coordDrift C (boardK C c δ κ))
        (8*boardK C c δ κ*C+2) := by
      obtain ⟨hs,hd⟩ := R.coordBound (signedValues _ _) (parent_out D) rfl
        (max_le_iff.mp large).1 i σ hw.2
      refine ⟨fun x hx => hs _ (mem_image_of_mem _ hx),?_⟩
      rw [show (∑ x ∈ f.T, f.law x*Y x) = _ from f.sum_support (coordStep f.g X f.m i σ)]
      exact hd
    rw [levelCost,if_pos hw]
    refine le_trans (sum_le_sum ?_) (S.charge_le (prob D) (norm D) hm hb small hv budget)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (prob D x hx)
    rw [levelCost]
    split
    next hc =>
      have ne := (watch_child f X x i σ hc).2
      have hn : 2 ≤ f.m := Margins.size A
      unfold Y
      rw [coordStep_eq _ _ _ _ hn,if_neg ne,child_g,child_m ⟨C,c,δ,κ,A⟩ hx,Nat.cast_sub (by omega : 1 ≤ f.m),Nat.cast_one]
      change charge L V _ (b*(σ*coord (trim f.g (labels x)) (trim (f.z+X (labels x)) (labels x))
        (f.m-1) i-t)) ≤ _
      exact le_of_eq (congrArg (charge L V ((f.m:ℝ)-1)) (by ring))
    next => exact (exp_pos _).le
  · rw [levelCost,if_neg hw]
    exact sum_nonpos fun x _ => by
      rw [levelCost,if_neg (fun h => hw (watch_child f X x i σ h).1),mul_zero]

theorem levels_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b*(8*boardK C c δ κ*C+2) ≤ f.m) (hv : 0 ≤ V)
    (budget : b*coordDrift C (boardK C c δ κ) + (b*(8*boardK C c δ κ*C+2))^2 ≤ V)
    (L t : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).levels L t b V ≤ f.levels L t b V := by
  simp only [levels,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (level_step A D large hb small hv budget L t i (-1))
    (level_step A D large hb small hv budget L t i 1)
end QD.Queens.Frame
end
end PartLevel

-- Barrier.lean
section PartBarrier
/-! Initial and stopping estimates for the coordinate cost. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {L t t₀ b V : ℝ}

theorem inactive (A : f.valid) (i : Label n) (absent : ¬∃ x ∈ f.T, i ∈ labels x) :
    f.s i = 1 ∧ f.g i = 0 ∧ f.z i = 0 := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have hh : load (support f.T) f.P i = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (absent ⟨x,hx,h⟩).elim
  have hs : f.s i = 1 := by simpa [hh] using a.bal i
  have hp : i ∈ (rows f.R ∪ cols f.U)ᶜ := by
    apply mem_compl.mpr
    intro hi
    exact one_ne_zero (hs.symm.trans (a.axis i hi))
  exact ⟨hs,(f.off_axes i).mpr hp,(exp_eq_one_iff _).mp ((a.diag i hp).2.symm.trans hs)⟩

theorem bounds_of_levels (A : f.valid) (ht : 0 < t) (hL : 0 < L)
    (hl : L ≤ (f.m:ℝ)) (hb : 0 ≤ b) (hv : 0 ≤ V) (h : f.levels L t b V < 1) :
    f.bounds t := by
  classical
  intro i
  by_cases live : ∃ x ∈ f.T, i ∈ labels x
  · have hs : f.levelCost L t b V i (-1) + f.levelCost L t b V i 1 < 1 :=
      lt_of_le_of_lt (single_le_sum (f := fun j =>
        f.levelCost L t b V j (-1) + f.levelCost L t b V j 1)
        (fun j _ => add_nonneg (f.level_nn j _) (f.level_nn j _)) (mem_univ i)) h
    have est (σ : ℝ) (hw : f.watch i σ) (low : f.levelCost L t b V i σ < 1) :
        σ*coord f.g f.z f.m i ≤ t := by
      rw [levelCost,if_pos hw,charge,exp_lt_one_iff] at low
      have ha : 0 ≤ allowance L V f.m :=
        mul_nonneg hv (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hL hl))
      by_contra! hgt
      exact low.not_ge (add_nonneg ha (mul_nonneg hb (sub_nonneg.mpr hgt.le)))
    apply abs_le.mpr
    constructor
    · have h₁ := est (-1) ⟨live,Or.inl rfl⟩ (lt_of_le_of_lt
        (le_add_of_nonneg_right (f.level_nn i _)) hs)
      linarith only [h₁]
    · rcases signedValues f.R f.U i with hz|ho
      · exact (coord_nonpos A i hz).trans ht.le
      · simpa only [one_mul] using est 1 ⟨live,Or.inr ⟨rfl,ho⟩⟩ (lt_of_le_of_lt
          (le_add_of_nonneg_left (f.level_nn i _)) hs)
  · obtain ⟨_,hg,hz⟩ := inactive A i live
    simpa [coord,axisHalf,hg,hz] using ht.le

theorem levels_start (hs : f.bounds t₀) (hb : 0 ≤ b) (hv : 0 ≤ V) :
    f.levels L t b V ≤ (Fintype.card (Label n):ℝ)*2*exp (V/L + b*(t₀-t)) := by
  have ha : allowance L V f.m ≤ V/L := by
    have hm : 0 ≤ V/(f.m:ℝ) := div_nonneg hv (Nat.cast_nonneg _)
    rw [allowance,mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one]
    exact sub_le_self _ hm
  let W := exp (V/L + b*(t₀-t))
  have est (i : Label n) (σ : ℝ) (hu : σ*coord f.g f.z f.m i ≤ t₀) :
      f.levelCost L t b V i σ ≤ W := by
    unfold levelCost
    split
    · exact exp_le_exp.mpr (add_le_add ha (mul_le_mul_of_nonneg_left
        (sub_le_sub hu le_rfl) hb))
    · exact (exp_pos _).le
  calc
    _ ≤ ∑ _i : Label n, (W + W) := by
      apply sum_le_sum
      intro i _
      obtain ⟨lo,hi⟩ := abs_le.mp (hs i)
      exact add_le_add (est i _ (by linarith only [lo])) (est i _ (by rwa [one_mul]))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold W; ring

end QD.Queens.Frame
end
end PartBarrier

-- Conflict.lean
section PartConflict
/-! Conditional survival of four unit-load labels.
The test for a pair of squares lower-bounds the number of hit axes
with the first two inclusion-exclusion terms. -/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {p : Finset ι → ℝ}
    {s g : ι → ℝ} {m C ρ : ℝ}

omit [DecidableEq ι] in
private lemma natPair (k : ℕ) :
    (if k = 0 then (1:ℝ) else 0) ≤ 1 - (k:ℝ) + k*(k-1:ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    linarith only [sq_nonneg ((k:ℝ)-1)]

private lemma pairsInCell (B e : Finset ι) (v : ℝ) :
    v * along (chi e) B * (along (chi e) B - 1) =
      ∑ i ∈ B, ∑ j ∈ B.erase i, v * chi e i * chi e j := by
  unfold along
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum]
  by_cases h : i ∈ e
  · rw [←add_sum_erase B _ hi]
    have h1 : chi e i = 1 := if_pos h
    rw [h1,add_sub_cancel_left]
  · have h0 : chi e i = 0 := if_neg h
    rw [h0,mul_zero,zero_mul,zero_mul]

private lemma pairExpectation (A : Parent S p s g m ρ)
    (B : Finset ι) (hB : B.card = 4) (hρ : 0 ≤ ρ) :
    (∑ e ∈ S, p e * along (chi e) B * (along (chi e) B - 1)) ≤ 12*ρ := by
  simp only [pairsInCell]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ B, 3*ρ := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ B.erase i, ρ := by
          apply sum_le_sum
          intro j hj
          refine le_trans (le_of_eq ?_) (neighbourCap A hρ i j).2
          rw [neighbour,star,sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases h : i ∈ e <;> by_cases k : j ∈ e <;>
            simp [chi,h,k,mem_erase,(mem_erase.mp hj).1]
        _ = _ := by rw [sum_const,card_erase_of_mem hi,hB,nsmul_eq_mul]; norm_num
    _ = _ := by rw [sum_const,hB,nsmul_eq_mul]; push_cast; ring

theorem Parent.fourSurvive (A : Parent S p s g m (C/m)) (hm : 2 ≤ m)
    (hc : 0 ≤ C) (B : Finset ι) (hB : B.card = 4)
    (hd : ∀ i ∈ B, load S p i = 1) :
    (∑ e ∈ S, p e * (if Disjoint B e then (1:ℝ) else 0))/m ≤ 1 - 4/m + 12*C/m^2 := by
  have hm0 : 0 < m := by linarith
  have step (e : Finset ι) (he : e ∈ S) :
      p e * (if Disjoint B e then (1:ℝ) else 0) ≤
      p e - p e * along (chi e) B + p e * along (chi e) B * (along (chi e) B - 1) := by
    have H := natPair (B ∩ e).card
    simp only [card_eq_zero,←disjoint_iff_inter_eq_empty] at H
    rw [chi_along]
    linarith only [mul_le_mul_of_nonneg_left H (A.weights e he).1]
  have upper := sum_le_sum step
  rw [sum_add_distrib,sum_sub_distrib,A.total,witness_hits,
      sum_congr rfl hd,sum_const,hB,nsmul_eq_mul,Nat.cast_ofNat] at upper
  have pairs := pairExpectation A B hB (by positivity)
  have H : (∑ e ∈ S, p e * (if Disjoint B e then (1:ℝ) else 0)) ≤
      m-4+12*(C/m) := by linarith only [upper,pairs]
  apply (div_le_div_of_nonneg_right H hm0.le).trans
  apply le_of_eq
  field_simp

def conflictCost (C : ℝ) := 192*C

theorem conflictStep {q : ℝ} (L : ℝ) (hm : 2 ≤ m) (hc : 0 ≤ C)
    (hs : q ≤ 1 - 4/m + 12*C/m^2) :
    (L/(m-1))^4*q ≤ (L/m)^4*exp (conflictCost C/m^2) := by
  let y := (m-1)/m
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hy : 1/2 ≤ y := (le_div_iff₀ hm0).mpr (by linarith)
  have hy0 : 0 ≤ y := by linarith
  have hy4 : (1/2:ℝ)^4 ≤ y^4 := pow_le_pow_left₀ (by norm_num) hy 4
  have bern : 1-4/m ≤ y^4 := by
    have pos := mul_nonneg (sq_nonneg (y-1)) (show 0 ≤ y^2+2*y+3 by positivity)
    have eq : 1-4/m = 4*y-3 := by unfold y; field_simp; ring
    rw [eq]
    linarith only [pos]
  have rhs : 12*C/m^2 ≤ y^4*(conflictCost C/m^2) := by
    have h := mul_le_mul_of_nonneg_right hy4 (show 0 ≤ 192*C/m^2 by positivity)
    unfold conflictCost
    exact le_trans (le_of_eq (by ring)) h
  have H : q ≤ y^4*exp (conflictCost C/m^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity : 0 ≤ y^4))
    linarith only [hs,bern,rhs]
  refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (L/(m-1))^4)).trans_eq ?_
  rw [←mul_assoc,←mul_pow]
  congr 2
  unfold y
  field_simp

namespace Queens
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {c δ κ : ℝ}
    {x y : Square n}

def fourAxes (x y : Square n) : Finset (Label n) :=
  {rowTag x.1,colTag x.2,rowTag y.1,colTag y.2}

lemma fourAxes_card (hne : x ≠ y) (hd : diff x=diff y ∨ plus x=plus y) :
    (fourAxes x y).card = 4 := by
  rw [diff_eq_iff,plus_eq_iff] at hd
  have hr : x.1 ≠ y.1 := by
    intro eq
    exact hne (Prod.ext eq (Fin.ext (by omega)))
  have hc : x.2 ≠ y.2 := by
    intro eq
    exact hne (Prod.ext (Fin.ext (by omega)) eq)
  simp [fourAxes,rowTag,colTag,hr,hc]

lemma Margins.axisLoad (A : Margins T R U P s z C c δ κ)
    (hx : x ∈ T) (hy : y ∈ T) :
    ∀ i ∈ fourAxes x y, load (support T) P i = 1 := by
  intro i hi
  have act : i ∈ rows R ∪ cols U := by
    simp only [fourAxes,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (A.mask x hx).1)
    · exact mem_union_right _ (mem_image_of_mem _ (A.mask x hx).2)
    · exact mem_union_left _ (mem_image_of_mem _ (A.mask y hy).1)
    · exact mem_union_right _ (mem_image_of_mem _ (A.mask y hy).2)
  linarith only [A.bal i,A.axis i act]

lemma surviveAxes {u : Square n} (hx : x ∈ remove T u) (hy : y ∈ remove T u) :
    Disjoint (fourAxes x y) (labels u) := by
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hx
  obtain ⟨_,k1,k2,_⟩ := mem_filter.mp hy
  simp [fourAxes,labels,rowTag,colTag,eq_comm]; grind

theorem Margins.conflict (A : Margins T R U P s z C c δ κ) (L : ℝ)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hd : diff x=diff y ∨ plus x=plus y) :
    (L/((R.card:ℝ)-1))^4 *
      (∑ u ∈ T, (P (labels u)/R.card) * (if x ∈ remove T u ∧ y ∈ remove T u then (1:ℝ) else 0))
    ≤ (L/(R.card:ℝ))^4 * exp (conflictCost C/(R.card:ℝ)^2) := by
  have hm : 2 ≤ (R.card:ℝ) := by exact_mod_cast A.size
  have hc : 0 ≤ C := by linarith only [A.caps]
  apply conflictStep L hm hc
  have h := A.regular.toParent.fourSurvive hm hc (fourAxes x y)
    (fourAxes_card hne hd) (A.axisLoad hx hy)
  rw [sumOver,div_eq_mul_inv,sum_mul] at h
  apply le_trans _ h
  apply sum_le_sum
  intro u hu
  rw [div_eq_mul_inv,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpos : 0 ≤ P (labels u) := (exp_pos _).le.trans_eq (A.logs u hu).symm
  by_cases ok : x ∈ remove T u ∧ y ∈ remove T u
  · rw [if_pos ok,if_pos (surviveAxes ok.1 ok.2)]
  · rw [if_neg ok,mul_zero]
    split <;> simp [hpos]

def conflicts (T : Finset (Square n)) :=
  (T ×ˢ T).filter fun z => z.1 ≠ z.2 ∧ (diff z.1 = diff z.2 ∨ plus z.1 = plus z.2)

def conflictPenalty (L C : ℝ) (T : Finset (Square n)) (m : ℝ) :=
  exp (allowance L (conflictCost C) m) * (L/m)^4 * (conflicts T).card

lemma childConflictCount (T : Finset (Square n)) (u : Square n) :
    ((conflicts (remove T u)).card : ℝ) =
    ∑ y ∈ conflicts T, if y.1 ∈ remove T u ∧ y.2 ∈ remove T u then (1:ℝ) else 0 := by
  rw [sum_boole]
  congr 2
  ext y
  simp only [conflicts,mem_filter,mem_product,remove]
  tauto

theorem Margins.conflictPenalty_step (A : Margins T R U P s z C c δ κ) (L : ℝ) :
    ∑ u ∈ T, (P (labels u)/R.card) *
        conflictPenalty L C (remove T u) (R.erase u.1).card ≤
      conflictPenalty L C T R.card := by
  let m := (R.card:ℝ)
  let V := allowance L (conflictCost C) (m-1)
  let W := allowance L (conflictCost C) m
  let B (y : Square n × Square n) (u : Square n) :=
    P (labels u)/m * (if y.1 ∈ remove T u ∧ y.2 ∈ remove T u then (1:ℝ) else 0)
  have hm : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hstep : exp V * exp (conflictCost C/m^2) ≤ exp W := by
    rw [←Real.exp_add,Real.exp_le_exp]
    have hc : 0 ≤ conflictCost C := by unfold conflictCost; linarith only [A.caps]
    unfold V W
    linarith only [allowance_step (L:=L) hc (show 1 < m by linarith)]
  have paid (y : Square n × Square n) (hy : y ∈ conflicts T) :
      exp V * ((L/(m-1))^4 * ∑ u ∈ T, B y u) ≤ exp W * (L/m)^4 := by
    obtain ⟨mem,ne,hd⟩ := mem_filter.mp hy
    obtain ⟨h1,h2⟩ := mem_product.mp mem
    refine le_trans (mul_le_mul_of_nonneg_left (A.conflict L h1 h2 ne hd) (exp_pos V).le) ?_
    change exp V * ((L/m)^4 * exp (conflictCost C/m^2)) ≤ _
    rw [mul_comm ((L/m)^4),←mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  have one (u : Square n) (hu : u ∈ T) :
      (P (labels u)/R.card) * conflictPenalty L C (remove T u) (R.erase u.1).card =
      ∑ y ∈ conflicts T, exp V * ((L/(m-1))^4 * B y u) := by
    have sz : ((R.erase u.1).card:ℝ) = m-1 := by
      rw [(removeSizes A.mask hu).1,Nat.cast_sub (show 1 ≤ R.card by have := A.size; omega),
        Nat.cast_one]
    rw [conflictPenalty,sz,childConflictCount]
    simp only [B,←mul_sum]
    change (P (labels u)/m) * (exp V * (L/(m-1))^4 * _) = _
    ring
  rw [sum_congr rfl one,sum_comm]
  have sum := sum_le_sum paid
  conv_lhs => arg 2; ext y; rw [←mul_sum,←mul_sum]
  apply sum.trans
  rw [sum_const,nsmul_eq_mul,conflictPenalty]
  exact le_of_eq (mul_comm _ _)

/-- Ordered conflicting pairs. Given the first square, the second
row and a diagonal direction, the second column is determined. -/
theorem conflicts_card (T : Finset (Square n)) : (conflicts T).card ≤ 2*n^3 := by
  let code (r : Square n × Square n) : Square n × Fin n × Bool :=
    (r.1,r.2.1,decide (diff r.1 = diff r.2))
  have inj : Set.InjOn code ↑(conflicts T) := by
    intro x hx y hy eq
    obtain ⟨_,_,hd⟩ := mem_filter.mp hx
    obtain ⟨_,_,he⟩ := mem_filter.mp hy
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨a,b,c⟩ := eq
    refine Prod.ext a (Prod.ext b (Fin.ext ?_))
    have common : diff x.2 = diff y.2 ∨ plus x.2 = plus y.2 := by
      by_cases h : diff x.1 = diff x.2
      · have hy' : diff y.1 = diff y.2 :=
          of_decide_eq_true (c.symm.trans (decide_eq_true h))
        exact Or.inl (h.symm.trans ((congrArg diff a).trans hy'))
      · have hy' : diff y.1 ≠ diff y.2 :=
          of_decide_eq_false (c.symm.trans (decide_eq_false h))
        exact Or.inr ((hd.resolve_left h).symm.trans
          ((congrArg plus a).trans (he.resolve_left hy')))
    rw [diff_eq_iff,plus_eq_iff] at common
    omega
  have H := card_le_card_of_injOn (s:=conflicts T) (t:=univ) code
    (fun x _ => mem_univ _) inj
  refine H.trans_eq ?_
  simp [Square]
  ring

end Queens
end QD
end
end PartConflict

-- Plan.lean

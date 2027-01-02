import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-! Quantitative matrix-free iteration, abstract interface from §§3–7.
E uses the nodal norm. F uses the continuous weighted inner product.
J is the frozen Jacobian. R divides by the diagonal factor at the nodes.
T reconstructs an element of F from samples in E, and A is the continuous
normalized operator. No formula for these data or proof for the actual
queen profiles is smuggled into this abstract target. -/
namespace SpectralA
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Bounds (J R : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] F) : Prop where
  symmetry : A.IsSymmetric
  low : ∀ v, ‖v‖ ^ 2 / 24 ≤ ⟪A v, v⟫
  high : ∀ v, ⟪A v, v⟫ ≤ 4 * ‖v‖ ^ 2
  interp : ∀ x, ‖T (R (J x)) - A (T x)‖ ≤ ‖T x‖ / 40
  smooth : ∀ x, ‖R (J x) - x‖ ≤ 32 * ‖T x‖
  reconstruct : ∀ x, ‖T x‖ ≤ 24 * ‖x‖
  weight : ∀ b, ‖T (R b)‖ ≤ 4 * ‖b‖
  scale : ∀ b, ‖R b‖ ≤ 10 * ‖b‖
  unscale : ∀ b, ‖b‖ ≤ 10 * ‖R b‖

def Stable (J : E →ₗ[ℝ] E) : Prop :=
  Function.Bijective J ∧ ∀ x, ‖x‖ ≤ 7690 * ‖J x‖

noncomputable def target (j : ℕ) (b : E) : ℝ :=
  min (1 / (10^31 * (2:ℝ)^j)) (‖b‖ / 4096)

def cap (j : ℕ) : ℕ := 240 * (j + 132)

def Reserve (J R : E →ₗ[ℝ] E) : Prop :=
  ∀ (j : ℕ) (b : E), ‖b‖ ≤ 1303 → ∀ d : ℕ → E, d 0 = 0 →
    (∀ i < cap j,
      ‖d (i+1) - (d i - (1/4:ℝ) • R (J (d i) + b))‖ ≤ target j b / (4 * 10^9)) →
    ‖J (d (cap j)) + b‖ ≤ target j b

def Claim (J R : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] F) : Prop :=
  FiniteDimensional ℝ E → Bounds J R T A → Stable J ∧ Reserve J R

end SpectralA


/-! Local finite-dimensional chord iteration with certified inexact corrections. -/
namespace SpectralA
open Metric Filter
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {J R : E →ₗ[ℝ] E} {T : E →ₗ[ℝ] F} {A : F →ₗ[ℝ] F}
    {f : E → E} {s : E}

noncomputable def ballAt (s : E) := closedBall s (1 / 10^18)

structure LocalData (f : E → E) (s : E) (J : E →ₗ[ℝ] E) : Prop where
  initial : ‖f s‖ ≤ 1 / 10^48
  jacobian : J = (fderiv ℝ f s).toLinearMap
  first : ∀ x ∈ ballAt s, DifferentiableAt ℝ f x
  second : ∀ x ∈ ballAt s, DifferentiableAt ℝ (fderiv ℝ f) x
  bound : ∀ x ∈ ballAt s, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 10^6

/-- Either check the actual linear defect or run the bounded perturbed reserve. -/
def Allowed (j : ℕ) (J R : E →ₗ[ℝ] E) (b c : E) : Prop :=
  ‖J c + b‖ ≤ target j b ∨
    ∃ d : ℕ → E, d 0 = 0 ∧ c = d (cap j) ∧ ∀ i < cap j,
      ‖d (i+1) - (d i - (1/4:ℝ) • R (J (d i) + b))‖ ≤ target j b / (4 * 10^9)

noncomputable def budget (j : ℕ) : ℝ :=
  (1/1000:ℝ)^j * (1/10^18) + 8000 * (1 / (10^31 * (2:ℝ)^j)) / (1 - 1/1000)

def ChordClaim (f : E → E) (s : E) (J R : E →ₗ[ℝ] E) : Prop :=
  (∃! z ∈ ballAt s, f z = 0) ∧
  ∀ z ∈ ballAt s, f z = 0 → ∀ j : ℕ, ∀ v : ℕ → E, v 0 = s →
    (∀ i < j, Allowed j J R (f (v i)) (v (i+1) - v i)) →
      v j ∈ ballAt s ∧ ‖v j - z‖ ≤ budget j

end SpectralA

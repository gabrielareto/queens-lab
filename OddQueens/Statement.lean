module

public import OddQueens.Board
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
Reference statement for the entry test of Jason Davies,
Peaceable Queens on Odd Squares, 2612.03110v1 (2026).
See (1.1), (1.2), (4.1), (4.5) and the premise of Proposition 5.1.
This file depends only on the ordinary board definitions and Mathlib.
-/

namespace OddQueens
noncomputable section
set_option autoImplicit false
open OddQueens.Model (A250000)

def P (t : ℝ) : ℝ :=
  t^6 + 134*t^5 - 1101*t^4 + 556*t^3 + 3703*t^2 - 1698*t - 27

def largestRoot (t : ℝ) : Prop := P t = 0 ∧ ∀ u : ℝ, P u = 0 → u ≤ t

def D₁ (t : ℝ) : ℝ :=
  7*t^6 + 450*t^5 - 2357*t^4 + 2312*t^3 + 1345*t^2 - 186*t - 3

/-- The formal derivative of the displayed sextic, expanded. -/
def P' (t : ℝ) : ℝ :=
  6*t^5 + 670*t^4 - 4404*t^3 + 1668*t^2 + 7406*t - 1698

def ξ (t : ℝ) : ℝ := Real.sqrt (D₁ t / (12*t^2*P' t))

def κ (t : ℝ) : ℝ :=
  -((t^2-1)*(t^4-46*t^3+120*t^2-26*t-1))/(2*D₁ t)

def T (n : ℕ) (t : ℝ) : ℝ :=
  7*(n:ℝ)^2/48 - (n:ℝ)/(24*t) - (ξ t * κ t)*Real.sqrt n

def loss (n : ℕ) : ℝ := 16600 + 31 * Real.sqrt n / 10^12

/-- The numerical test of Proposition 5.1 for a specified error h. -/
def test (n : ℕ) (t h : ℝ) : Prop :=
  0 ≤ h ∧ T n t - h ≤ (A250000 n:ℝ) ∧ Real.sqrt n ≥ 10^9*(h + 200000)

/-- Direct definition using separate integer coordinate comparisons.
The sign of the difference is reversed from the imported board convention. -/
def separated {n : ℕ} (W B : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ W, ∀ q ∈ B,
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    (p.2.val : ℤ) - p.1.val ≠ (q.2.val : ℤ) - q.1.val ∧
    (p.1.val : ℤ) + p.2.val ≠ (q.1.val : ℤ) + q.2.val

def BoardTest (n : ℕ) (t h : ℝ) : Prop :=
  0 ≤ h ∧ Real.sqrt n ≥ 10^9*(h + 200000) ∧
    ∃ W B : Finset (Fin n × Fin n), separated W B ∧
      T n t - h ≤ (W.card:ℝ) ∧ T n t - h ≤ (B.card:ℝ)

def Claim : Prop :=
  (∃ t : ℝ, largestRoot t) ∧
  ∀ n : ℕ, Odd n → 5*10^28 ≤ n →
    ∀ t : ℝ, largestRoot t → test n t (loss n)

end
end OddQueens

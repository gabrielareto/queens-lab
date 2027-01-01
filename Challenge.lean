module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

public section

/-!
# A uniform entry bound for peaceable queens on odd boards

This is Theorem 1 of the accompanying note. We use the ordinary square board.
Only queens of different colours must avoid one another. The two sets below
are chosen together. Differences are taken in the integers, without wrapping.
The conclusion includes positivity of the scale, the nonnegative loss
and the size test of Davies, *Peaceable Queens on Odd Squares*
(2612.03110v1), equations (1.1), (1.2), (4.1), (4.5).

The result supplies the hypothesis of his Proposition 5.1. Its upper bound
and the conjecture for all sizes are outside this statement.
-/

/-- A single largest real root sets the scale for every odd side in the range.
Both army sizes reach the prescribed threshold on the same board. -/
theorem OddQueens.entry_bound :
    let P := fun t : ℝ => t^6 + 134*t^5 - 1101*t^4 + 556*t^3 + 3703*t^2 - 1698*t - 27
    ∃ t : ℝ, P t = 0 ∧ (∀ u : ℝ, P u = 0 → u ≤ t) ∧
    let D := 7*t^6 + 450*t^5 - 2357*t^4 + 2312*t^3 + 1345*t^2 - 186*t - 3
    let slope := 6*t^5 + 670*t^4 - 4404*t^3 + 1668*t^2 + 7406*t - 1698
    let ξ := Real.sqrt (D / (12*t^2*slope))
    let κ := -((t^2-1)*(t^4-46*t^3+120*t^2-26*t-1))/(2*D)
    0 < t ∧ 0 < D ∧ 0 < slope ∧ 0 < ξ ∧
    ∀ n : ℕ, Odd n → 5*10^28 ≤ n →
      let X := Real.sqrt n
      let T := 7*(n:ℝ)^2/48 - (n:ℝ)/(24*t) - (ξ*κ)*X
      let h := 16600 + 31*X/10^12
      0 ≤ h ∧ X ≥ 10^9*(h + 200000) ∧
        ∃ W B : Finset (Fin n × Fin n),
          (∀ p ∈ W, ∀ q ∈ B,
            p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
            (p.2.val : ℤ) - p.1.val ≠ (q.2.val : ℤ) - q.1.val ∧
            (p.1.val : ℤ) + p.2.val ≠ (q.1.val : ℤ) + q.2.val) ∧
          T - h ≤ (W.card : ℝ) ∧ T - h ≤ (B.card : ℝ) := by
  sorry

module

public import OddQueens.Bridge

public section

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
  obtain ⟨t, h⟩ := OddQueens.root_exists
  obtain ⟨ht,hd,hp,hx,_⟩ := OddQueens.scale_spec h
  exact ⟨t, h.1, h.2, ht, hd, hp, hx, fun n odd big => OddQueens.on_board n odd big t h⟩

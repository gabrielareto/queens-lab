import AnyTolerance
open Real Filter
open scoped Topology
/- A target expressed by absolute distances rather than diagonal labels. -/
namespace IndependentTarget
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}

theorem count_eq (n : ℕ) : count n = Green97.numQueens n := Green97.counts n

def rate (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ)^((1:ℝ)/n) / n) atTop (𝓝 (exp (-c)))

theorem audited :
    ∃! c : ℝ, rate c ∧ ∀ ε : ℚ, 0 < ε →
      ((QueenGrid.compute ε).1:ℝ) ≤ c ∧ c ≤ ((QueenGrid.compute ε).2:ℝ) ∧
      (QueenGrid.compute ε).2 - (QueenGrid.compute ε).1 < ε := by
  simp only [rate, count_eq]
  exact ⟨Border.alpha, ⟨Border.simkin_rate, QueenGrid.arbitrary Border.simkin_rate⟩,
    fun _ h => Border.rate_unique h.1⟩

example : True := by
  fail_if_success
    have wrong : ∀ c : ℝ, ∀ ε : ℚ, 0 < ε →
      ((QueenGrid.compute ε).1:ℝ) ≤ c ∧ c ≤ ((QueenGrid.compute ε).2:ℝ) ∧
      (QueenGrid.compute ε).2 - (QueenGrid.compute ε).1 < ε := @QueenGrid.arbitrary
  trivial
end IndependentTarget
#print axioms IndependentTarget.audited
#check IndependentTarget.audited
#eval QueenGrid.precision (1/10)
#eval QueenGrid.minimum 0 1
#eval QueenGrid.energy (n:=1) (d:=1) (fun _ => ⟨77,by decide⟩)

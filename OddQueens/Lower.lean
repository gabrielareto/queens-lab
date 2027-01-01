module

public import OddQueens.Ray
public import OddQueens.Reals

@[expose] public section

/- The lower bound with its explicit witness. -/
open OddQueens.Model RayProof
namespace RayReal

theorem lower (n : ℕ) (odd : n % 2 = 1) (big : 5*10^28 ≤ n) :
    ∃ t x τ : ℝ, Parameters n t x τ ∧
       let h : ℝ := 16600 + 31*x/10^12
       0 ≤ h ∧ target n t τ ≤ (A250000 n:ℝ)+h ∧ 10^9*(h+200000) ≤ x :=
  RayProof.existence odd big ivt roots nearest

/-- At fixed real parameters it is unnecessary to use uniqueness of
the root of the sextic in the enclosing interval. -/
theorem entry_at {n : ℕ} (odd : n % 2 = 1) (big : 5*10^28 ≤ n) {t x τ : ℝ}
    (p : Parameters n t x τ) : Entry n t x τ := RayProof.entry odd big p nearest

end RayReal

import Profile129
import Fold

namespace AlphaBoard
open QD.Queens QD.Queens.StartFit

/-- Only rational numbers, finite sums and comparisons on the fixed coefficient table.
    Literal enumeration at this scale is impractical. -/
def ResidualChecks : Prop :=
  (∑ i, (qrowErr trial i)^2) ≤ (side:ℚ)/10^130 ∧
  (∑ k : Fin (2*side-1), (qdiagErr trial (.inr k))^2) ≤ (side:ℚ)/(2*10^134) ∧
  (∀ i, |qrowErr trial i| ≤ 1/100000) ∧
  (∀ k : Fin (2*side-1), |qdiagErr trial (.inr k)| ≤ 1/100000)

def Check : Prop := ResidualChecks ∧ PriceBand trial

instance : Decidable ResidualChecks := by unfold ResidualChecks; infer_instance
instance : Decidable Check := by unfold Check; infer_instance

theorem residuals (h : ResidualChecks) : QTests trial :=
  fold_tests (n:=side) data_pass h.1 h.2.1 h.2.2.1 h.2.2.2

theorem discrete_window (h : Check) :
    (1000*(Rate129.mantissa:ℝ) + 639)/10^131 ≤ Border.alpha ∧
    Border.alpha ≤ (1000*(Rate129.mantissa:ℝ) + 924)/10^131 :=
  precise (price_test factors_pass (residuals h.1) h.2)

theorem conditional_digits (h : Check) : Rate129.Goal :=
  selected (residuals h.1) h.2

/-- Mutation check. The conditional implication does not by itself
    constitute a theorem about the digits without an input. -/
example : True := by
  fail_if_success
    have unconditional : Rate129.Goal := conditional_digits
  trivial

end AlphaBoard
#print axioms AlphaBoard.residuals
#print axioms AlphaBoard.discrete_window
#print axioms AlphaBoard.conditional_digits
#check @AlphaBoard.conditional_digits

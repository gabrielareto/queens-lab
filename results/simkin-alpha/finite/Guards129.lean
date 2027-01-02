import Handoff129

/-! Integer guards on the original witness, and sensitivity controls on the
folded records. These do not assert that a table is an evaluation of a line. -/
namespace AlphaBoard.Pieces
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def weighted (b : ℕ) (p : List ℤ) := p.foldr (fun a z => a.natAbs + b*z) 0

def guardRow (p : List ℤ) : Bool :=
  match p with
  | [] => false
  | a :: xs =>
    decide (xs.length = 53 ∧ 0 < a ∧ weighted 2 p < 5*scale ∧
      30 * weighted 3 xs ≤ a.natAbs)

theorem weight_tests :
    axialData.all guardRow = true ∧ slantData.all guardRow = true := by
  decide +kernel

/-- Adding one last-place unit to every axial log entry must fail. -/
def changedLogs : Data :=
  { saved with la := saved.la.map (fun v => v + 10^16) }

/-- Input has the expected length but row contributions are doubled. -/
def doubledRows : Data :=
  { saved with r2 := saved.r2.map (fun v => 2*v) }

theorem price_rejected :
    changedLogs.la.length = 64 ∧ ¬ Ready changedLogs := by decide +kernel

theorem energy_rejected :
    doubledRows.r2.length = 128 ∧ ¬ Ready doubledRows := by decide +kernel

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.weight_tests
#print axioms AlphaBoard.Pieces.price_rejected
#print axioms AlphaBoard.Pieces.energy_rejected

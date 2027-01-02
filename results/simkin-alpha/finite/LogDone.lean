import LogSound
import LogTables

namespace AlphaBoard.Pieces
open PieceCert
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

theorem log_tests : LogTests saved := by
  constructor
  · intro j
    have H := all_models axis_checked axialData_bounds.1 j
    rw [Int.cast_zero] at H
    exact H
  · intro j
    have H := all_models slant_checked slantData_bounds.1 j
    rw [Int.cast_one] at H
    exact H

theorem remaining (h : CellTests saved) : Rate129.Goal :=
  conditional_129 h log_tests

example : True := by
  fail_if_success
    have unconditional : Rate129.Goal := remaining
  trivial

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.log_tests
#print axioms AlphaBoard.Pieces.remaining
#check @AlphaBoard.Pieces.log_tests
#check @AlphaBoard.Pieces.remaining

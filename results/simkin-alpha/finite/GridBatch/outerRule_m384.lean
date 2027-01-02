import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m384_b00 : ([384, 385, 386, 387] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m384_b04 : ([388, 389, 390, 391] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m384_b08 : ([392, 393, 394, 395] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m384_b12 : ([396, 397, 398, 399] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m384 : ([384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m384_b00 outerRule_m384_b04) (combine outerRule_m384_b08 outerRule_m384_b12))
end GridRule

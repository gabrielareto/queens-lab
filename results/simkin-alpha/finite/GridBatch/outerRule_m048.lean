import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m048_b00 : ([48, 49, 50, 51] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m048_b04 : ([52, 53, 54, 55] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m048_b08 : ([56, 57, 58, 59] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m048_b12 : ([60, 61, 62, 63] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m048 : ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m048_b00 outerRule_m048_b04) (combine outerRule_m048_b08 outerRule_m048_b12))
end GridRule

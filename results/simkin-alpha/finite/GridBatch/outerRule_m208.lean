import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m208_b00 : ([208, 209, 210, 211] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m208_b04 : ([212, 213, 214, 215] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m208_b08 : ([216, 217, 218, 219] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m208_b12 : ([220, 221, 222, 223] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m208 : ([208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m208_b00 outerRule_m208_b04) (combine outerRule_m208_b08 outerRule_m208_b12))
end GridRule

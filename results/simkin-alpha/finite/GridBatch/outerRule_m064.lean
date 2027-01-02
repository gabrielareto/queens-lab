import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m064_b00 : ([64, 65, 66, 67] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m064_b04 : ([68, 69, 70, 71] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m064_b08 : ([72, 73, 74, 75] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m064_b12 : ([76, 77, 78, 79] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m064 : ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m064_b00 outerRule_m064_b04) (combine outerRule_m064_b08 outerRule_m064_b12))
end GridRule

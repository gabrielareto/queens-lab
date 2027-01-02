import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m224_b00 : ([224, 225, 226, 227] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m224_b04 : ([228, 229, 230, 231] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m224_b08 : ([232, 233, 234, 235] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m224_b12 : ([236, 237, 238, 239] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m224 : ([224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m224_b00 outerRule_m224_b04) (combine outerRule_m224_b08 outerRule_m224_b12))
end GridRule

import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m032_b00 : ([32, 33, 34, 35] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m032_b04 : ([36, 37, 38, 39] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m032_b08 : ([40, 41, 42, 43] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m032_b12 : ([44, 45, 46, 47] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m032 : ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m032_b00 outerRule_m032_b04) (combine outerRule_m032_b08 outerRule_m032_b12))
end GridRule

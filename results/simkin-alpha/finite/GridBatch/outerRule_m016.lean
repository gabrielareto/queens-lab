import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m016_b00 : ([16, 17, 18, 19] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m016_b04 : ([20, 21, 22, 23] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m016_b08 : ([24, 25, 26, 27] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m016_b12 : ([28, 29, 30, 31] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m016 : ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m016_b00 outerRule_m016_b04) (combine outerRule_m016_b08 outerRule_m016_b12))
end GridRule

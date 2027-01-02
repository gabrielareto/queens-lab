import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m096_b00 : ([96, 97, 98, 99] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m096_b04 : ([100, 101, 102, 103] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m096_b08 : ([104, 105, 106, 107] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m096_b12 : ([108, 109, 110, 111] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m096 : ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m096_b00 outerRule_m096_b04) (combine outerRule_m096_b08 outerRule_m096_b12))
end GridRule

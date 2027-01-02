import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m080_b00 : ([80, 81, 82, 83] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m080_b04 : ([84, 85, 86, 87] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m080_b08 : ([88, 89, 90, 91] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m080_b12 : ([92, 93, 94, 95] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m080 : ([80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m080_b00 outerRule_m080_b04) (combine outerRule_m080_b08 outerRule_m080_b12))
end GridRule

import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m160_b00 : ([160, 161, 162, 163] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m160_b04 : ([164, 165, 166, 167] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m160_b08 : ([168, 169, 170, 171] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m160_b12 : ([172, 173, 174, 175] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m160 : ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m160_b00 outerRule_m160_b04) (combine outerRule_m160_b08 outerRule_m160_b12))
end GridRule

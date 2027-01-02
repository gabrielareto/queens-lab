import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m240_b00 : ([240, 241, 242, 243] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m240_b04 : ([244, 245, 246, 247] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m240_b08 : ([248, 249, 250, 251] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m240_b12 : ([252, 253, 254, 255] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m240 : ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m240_b00 outerRule_m240_b04) (combine outerRule_m240_b08 outerRule_m240_b12))
end GridRule

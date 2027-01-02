import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m000_b00 : ([0, 1, 2, 3] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m000_b04 : ([4, 5, 6, 7] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m000_b08 : ([8, 9, 10, 11] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m000_b12 : ([12, 13, 14, 15] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m000 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m000_b00 outerRule_m000_b04) (combine outerRule_m000_b08 outerRule_m000_b12))
end GridRule

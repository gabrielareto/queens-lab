import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m192_b00 : ([192, 193, 194, 195] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m192_b04 : ([196, 197, 198, 199] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m192_b08 : ([200, 201, 202, 203] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m192_b12 : ([204, 205, 206, 207] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m192 : ([192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m192_b00 outerRule_m192_b04) (combine outerRule_m192_b08 outerRule_m192_b12))
end GridRule

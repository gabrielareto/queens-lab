import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m256_b00 : ([256, 257, 258, 259] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m256_b04 : ([260, 261, 262, 263] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m256_b08 : ([264, 265, 266, 267] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m256_b12 : ([268, 269, 270, 271] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m256 : ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m256_b00 outerRule_m256_b04) (combine outerRule_m256_b08 outerRule_m256_b12))
end GridRule

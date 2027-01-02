import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m336_b00 : ([336, 337, 338, 339] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m336_b04 : ([340, 341, 342, 343] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m336_b08 : ([344, 345, 346, 347] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m336_b12 : ([348, 349, 350, 351] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m336 : ([336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m336_b00 outerRule_m336_b04) (combine outerRule_m336_b08 outerRule_m336_b12))
end GridRule

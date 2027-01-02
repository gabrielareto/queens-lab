import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m368_b00 : ([368, 369, 370, 371] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m368_b04 : ([372, 373, 374, 375] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m368_b08 : ([376, 377, 378, 379] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m368_b12 : ([380, 381, 382, 383] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m368 : ([368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m368_b00 outerRule_m368_b04) (combine outerRule_m368_b08 outerRule_m368_b12))
end GridRule

import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m352_b00 : ([352, 353, 354, 355] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m352_b04 : ([356, 357, 358, 359] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m352_b08 : ([360, 361, 362, 363] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m352_b12 : ([364, 365, 366, 367] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m352 : ([352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m352_b00 outerRule_m352_b04) (combine outerRule_m352_b08 outerRule_m352_b12))
end GridRule

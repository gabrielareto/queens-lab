import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m416_b00 : ([416, 417, 418, 419] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m416_b04 : ([420, 421, 422, 423] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m416_b08 : ([424, 425, 426] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m416 : ([416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m416_b00 outerRule_m416_b04) outerRule_m416_b08)
end GridRule

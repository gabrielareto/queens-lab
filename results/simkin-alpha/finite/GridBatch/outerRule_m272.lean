import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m272_b00 : ([272, 273, 274, 275] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m272_b04 : ([276, 277, 278, 279] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m272_b08 : ([280, 281, 282, 283] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m272_b12 : ([284, 285, 286, 287] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m272 : ([272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m272_b00 outerRule_m272_b04) (combine outerRule_m272_b08 outerRule_m272_b12))
end GridRule

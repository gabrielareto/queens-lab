import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m320_b00 : ([320, 321, 322, 323] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m320_b04 : ([324, 325, 326, 327] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m320_b08 : ([328, 329, 330, 331] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m320_b12 : ([332, 333, 334, 335] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m320 : ([320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m320_b00 outerRule_m320_b04) (combine outerRule_m320_b08 outerRule_m320_b12))
end GridRule

import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m112_b00 : ([112, 113, 114, 115] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m112_b04 : ([116, 117, 118, 119] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m112_b08 : ([120, 121, 122, 123] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m112_b12 : ([124, 125, 126, 127] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m112 : ([112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m112_b00 outerRule_m112_b04) (combine outerRule_m112_b08 outerRule_m112_b12))
end GridRule

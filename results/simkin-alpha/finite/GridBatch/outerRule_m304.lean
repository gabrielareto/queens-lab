import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m304_b00 : ([304, 305, 306, 307] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m304_b04 : ([308, 309, 310, 311] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m304_b08 : ([312, 313, 314, 315] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m304_b12 : ([316, 317, 318, 319] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m304 : ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m304_b00 outerRule_m304_b04) (combine outerRule_m304_b08 outerRule_m304_b12))
end GridRule

import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m128_b00 : ([128, 129, 130, 131] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m128_b04 : ([132, 133, 134, 135] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m128_b08 : ([136, 137, 138, 139] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m128_b12 : ([140, 141, 142, 143] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m128 : ([128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m128_b00 outerRule_m128_b04) (combine outerRule_m128_b08 outerRule_m128_b12))
end GridRule

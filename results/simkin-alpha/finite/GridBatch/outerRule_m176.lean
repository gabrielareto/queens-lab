import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m176_b00 : ([176, 177, 178, 179] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m176_b04 : ([180, 181, 182, 183] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m176_b08 : ([184, 185, 186, 187] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m176_b12 : ([188, 189, 190, 191] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m176 : ([176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m176_b00 outerRule_m176_b04) (combine outerRule_m176_b08 outerRule_m176_b12))
end GridRule

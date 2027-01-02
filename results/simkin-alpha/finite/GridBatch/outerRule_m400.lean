import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m400_b00 : ([400, 401, 402, 403] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m400_b04 : ([404, 405, 406, 407] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m400_b08 : ([408, 409, 410, 411] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m400_b12 : ([412, 413, 414, 415] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m400 : ([400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m400_b00 outerRule_m400_b04) (combine outerRule_m400_b08 outerRule_m400_b12))
end GridRule

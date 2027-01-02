import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem outerRule_m288_b00 : ([288, 289, 290, 291] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m288_b04 : ([292, 293, 294, 295] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m288_b08 : ([296, 297, 298, 299] : List Nat).all (check outerRule) = true := by decide +kernel
private theorem outerRule_m288_b12 : ([300, 301, 302, 303] : List Nat).all (check outerRule) = true := by decide +kernel
theorem outerRule_m288 : ([288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303] : List Nat).all (check outerRule) = true :=
  (combine (combine outerRule_m288_b00 outerRule_m288_b04) (combine outerRule_m288_b08 outerRule_m288_b12))
end GridRule

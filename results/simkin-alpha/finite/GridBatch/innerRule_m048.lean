import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem innerRule_m048_b00 : ([48, 49, 50, 51] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b04 : ([52, 53, 54, 55] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b08 : ([56, 57, 58, 59] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b12 : ([60, 61, 62, 63] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b16 : ([64, 65, 66, 67] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b20 : ([68, 69, 70, 71] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b24 : ([72, 73, 74, 75] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b28 : ([76, 77, 78, 79] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b32 : ([80, 81, 82, 83] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b36 : ([84, 85, 86, 87] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b40 : ([88, 89, 90, 91] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m048_b44 : ([92, 93, 94, 95] : List Nat).all (check innerRule) = true := by decide +kernel
theorem innerRule_m048 : ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] : List Nat).all (check innerRule) = true :=
  (combine (combine (combine (combine innerRule_m048_b00 innerRule_m048_b04) (combine innerRule_m048_b08 innerRule_m048_b12)) (combine (combine innerRule_m048_b16 innerRule_m048_b20) (combine innerRule_m048_b24 innerRule_m048_b28))) (combine (combine innerRule_m048_b32 innerRule_m048_b36) (combine innerRule_m048_b40 innerRule_m048_b44)))
end GridRule

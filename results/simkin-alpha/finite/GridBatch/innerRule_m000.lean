import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem innerRule_m000_b00 : ([0, 1, 2, 3] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b04 : ([4, 5, 6, 7] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b08 : ([8, 9, 10, 11] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b12 : ([12, 13, 14, 15] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b16 : ([16, 17, 18, 19] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b20 : ([20, 21, 22, 23] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b24 : ([24, 25, 26, 27] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b28 : ([28, 29, 30, 31] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b32 : ([32, 33, 34, 35] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b36 : ([36, 37, 38, 39] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b40 : ([40, 41, 42, 43] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m000_b44 : ([44, 45, 46, 47] : List Nat).all (check innerRule) = true := by decide +kernel
theorem innerRule_m000 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] : List Nat).all (check innerRule) = true :=
  (combine (combine (combine (combine innerRule_m000_b00 innerRule_m000_b04) (combine innerRule_m000_b08 innerRule_m000_b12)) (combine (combine innerRule_m000_b16 innerRule_m000_b20) (combine innerRule_m000_b24 innerRule_m000_b28))) (combine (combine innerRule_m000_b32 innerRule_m000_b36) (combine innerRule_m000_b40 innerRule_m000_b44)))
end GridRule

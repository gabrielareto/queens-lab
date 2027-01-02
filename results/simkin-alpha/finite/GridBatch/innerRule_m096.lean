import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem innerRule_m096_b00 : ([96, 97, 98, 99] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b04 : ([100, 101, 102, 103] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b08 : ([104, 105, 106, 107] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b12 : ([108, 109, 110, 111] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b16 : ([112, 113, 114, 115] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b20 : ([116, 117, 118, 119] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b24 : ([120, 121, 122, 123] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b28 : ([124, 125, 126, 127] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b32 : ([128, 129, 130, 131] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b36 : ([132, 133, 134, 135] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b40 : ([136, 137, 138, 139] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m096_b44 : ([140, 141, 142, 143] : List Nat).all (check innerRule) = true := by decide +kernel
theorem innerRule_m096 : ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] : List Nat).all (check innerRule) = true :=
  (combine (combine (combine (combine innerRule_m096_b00 innerRule_m096_b04) (combine innerRule_m096_b08 innerRule_m096_b12)) (combine (combine innerRule_m096_b16 innerRule_m096_b20) (combine innerRule_m096_b24 innerRule_m096_b28))) (combine (combine innerRule_m096_b32 innerRule_m096_b36) (combine innerRule_m096_b40 innerRule_m096_b44)))
end GridRule

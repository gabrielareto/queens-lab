import RuleNodes
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem innerRule_m144_b00 : ([144, 145, 146, 147] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m144_b04 : ([148, 149, 150, 151] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m144_b08 : ([152, 153, 154, 155] : List Nat).all (check innerRule) = true := by decide +kernel
private theorem innerRule_m144_b12 : ([156, 157, 158, 159] : List Nat).all (check innerRule) = true := by decide +kernel
theorem innerRule_m144 : ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List Nat).all (check innerRule) = true :=
  (combine (combine innerRule_m144_b00 innerRule_m144_b04) (combine innerRule_m144_b08 innerRule_m144_b12))
end GridRule

import GridBatch.innerRule_m000
import GridBatch.innerRule_m048
import GridBatch.innerRule_m096
import GridBatch.innerRule_m144
import GridBatch.outerRule_m000
import GridBatch.outerRule_m016
import GridBatch.outerRule_m032
import GridBatch.outerRule_m048
import GridBatch.outerRule_m064
import GridBatch.outerRule_m080
import GridBatch.outerRule_m096
import GridBatch.outerRule_m112
import GridBatch.outerRule_m128
import GridBatch.outerRule_m144
import GridBatch.outerRule_m160
import GridBatch.outerRule_m176
import GridBatch.outerRule_m192
import GridBatch.outerRule_m208
import GridBatch.outerRule_m224
import GridBatch.outerRule_m240
import GridBatch.outerRule_m256
import GridBatch.outerRule_m272
import GridBatch.outerRule_m288
import GridBatch.outerRule_m304
import GridBatch.outerRule_m320
import GridBatch.outerRule_m336
import GridBatch.outerRule_m352
import GridBatch.outerRule_m368
import GridBatch.outerRule_m384
import GridBatch.outerRule_m400
import GridBatch.outerRule_m416
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace GridRule
private theorem pack {a b : List Nat} {p : Nat → Bool} (h : a.all p = true) (e : a = b) : b.all p = true := e ▸ h

theorem innerRule_checks : shape innerRule = true ∧
    (List.range 160).all (check innerRule) = true :=
  by
    have H := (combine (combine innerRule_m000 innerRule_m048) (combine innerRule_m096 innerRule_m144))
    refine ⟨by decide +kernel, ?_⟩
    exact pack H (by decide +kernel)
#print axioms innerRule_checks

theorem outerRule_checks : shape outerRule = true ∧
    (List.range 427).all (check outerRule) = true :=
  by
    have H := (combine (combine (combine (combine (combine outerRule_m000 outerRule_m016) (combine outerRule_m032 outerRule_m048)) (combine (combine outerRule_m064 outerRule_m080) (combine outerRule_m096 outerRule_m112))) (combine (combine (combine outerRule_m128 outerRule_m144) (combine outerRule_m160 outerRule_m176)) (combine (combine outerRule_m192 outerRule_m208) (combine outerRule_m224 outerRule_m240)))) (combine (combine (combine (combine outerRule_m256 outerRule_m272) (combine outerRule_m288 outerRule_m304)) (combine (combine outerRule_m320 outerRule_m336) (combine outerRule_m352 outerRule_m368))) (combine (combine outerRule_m384 outerRule_m400) outerRule_m416)))
    refine ⟨by decide +kernel, ?_⟩
    exact pack H (by decide +kernel)
#print axioms outerRule_checks
end GridRule

import Direct
import LCM
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open VertexQuestion
open Corner

-- Type-check against the target defined separately in Question.lean.
example : ∀ q : ℕ, 9 ≤ q → FirstQuestion q := Corner.answer
example : ∀ q : ℕ, 11 ≤ q → Realized q (B q) ∧ A q < B q := Corner.familyB

#check @Corner.answer
#check @Corner.familyA
#check @Corner.familyB
#check @Corner.tenPercent
#check @Corner.direct
#check @Corner.Ready.step
#print VertexQuestion.Vertex
#print VertexQuestion.Clears
#print VertexQuestion.Realized
#print VertexQuestion.FirstQuestion
#print Corner.Obstruction
#print Corner.upTo
#print Corner.seq
#print axioms Queens9.unique
#print axioms Queens11.unique
#print axioms Corner.seed9
#print axioms Corner.seed11
#print axioms Corner.answer
#print axioms Corner.familyA
#print axioms Corner.familyB
#print axioms Corner.tenPercent
#print axioms Corner.direct
#print axioms Corner.at12
#print axioms Corner.at16
#print axioms Corner.at17
#print axioms Corner.at20
#print axioms Corner.at24
#print axioms Corner.at26
#print axioms Corner.at31

open Lean in
run_cmd do
  for (decl, dep) in [(``Corner.seed9, ``Queens9.unique), (``Corner.seed11, ``Queens11.unique)] do
    let ci ← getConstInfo decl
    unless ci.getUsedConstantsAsSet.contains dep do
      throwError "expected a direct dependency of {decl} on {dep}"
    logInfo m!"Direct proof dependency confirmed for {decl} on {dep}"
  for decl in [``Corner.answer, ``Corner.familyA, ``Corner.familyB, ``Corner.tenPercent, ``Corner.direct,
      ``Corner.at12, ``Corner.at16, ``Corner.at17, ``Corner.at20, ``Corner.at24,
      ``Corner.at26, ``Corner.at31] do
    for ax in (← collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

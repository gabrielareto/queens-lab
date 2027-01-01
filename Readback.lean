module

import OddQueens.Join
import Solution

open OddQueens
#check @RayReal.lower
#print OddQueens.Claim
#check @OddQueens.parameters_iff
#check @OddQueens.entry_iff
#check @OddQueens.test_iff_board
#print axioms RayReal.lower
#print axioms OddQueens.main
#print axioms OddQueens.on_board

theorem auditIndependent (n : ℕ) (odd : Odd n) (big : n ≥ 5*10^28) (r : ℝ) (root : OddQueens.largestRoot r) :
    ∃ W B : Finset (Fin n × Fin n), (∀ p ∈ W, ∀ q ∈ B,
      p.1.val ≠ q.1.val ∧ p.2.val ≠ q.2.val ∧
      (p.1.val:ℤ)+p.2.val ≠ (q.1.val:ℤ)+q.2.val ∧
      (p.1.val:ℤ)+q.2.val ≠ (q.1.val:ℤ)+p.2.val) ∧
      (OddQueens.T n r - (16600 + 31*Real.sqrt n/10^12) ≤ ((min W.card B.card : ℕ) : ℝ)) ∧
      969*Real.sqrt n ≥ 216600*10^12 := by
  obtain ⟨t,x,τ,p,u⟩ := RayReal.lower n (Nat.odd_iff.mp odd) big
  have g := (OddQueens.scales p).1
  have hh : t = r := le_antisymm (root.2 t g.1) (g.2 r root.1)
  subst r
  have h := (entry_iff p).mp u
  obtain ⟨_,v,W,B,a,b,c⟩ := (test_iff_board n t _).mp h
  refine ⟨W,B,?_,?_,?_⟩
  · intro j l k m
    specialize a j l k m
    omega
  · rw [Nat.cast_min]
    exact le_min b c
  · unfold loss at v
    linarith
#print axioms auditIndependent

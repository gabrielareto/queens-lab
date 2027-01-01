module

import OddQueens.Join
import Solution


open OddQueens OddQueens.Model

-- Independent sign control. Natural subtraction would collapse both differences to 0.
example : ¬ OnLine (n:=4) (0,1) (1,3) := by unfold OnLine; decide +kernel
example : (0:ℕ)-1 = 1-3 := by decide +kernel
example : OnLine (n:=3) (0,0) (1,1) := by unfold OnLine; decide +kernel
example : ¬ OnLine (n:=3) (0,0) (1,2) := by unfold OnLine; decide +kernel
example : OnLine (n:=3) (0,2) (1,1) := by unfold OnLine; decide +kernel
example : OnLine (n:=3) (0,1) (0,1) := by unfold OnLine; decide +kernel

-- First odd side covered. A factor-of-ten mutation makes the size test impossible.
theorem first_odd : Odd (5*10^28+1 : ℕ) := by
  apply Nat.odd_iff.mpr
  decide +kernel

theorem positive_control :
    ∃ t : ℝ, largestRoot t ∧ BoardTest (5*10^28+1) t (loss (5*10^28+1)) := by
  obtain ⟨t,g⟩ := root_exists
  exact ⟨t,g,on_board _ first_odd (by omega) t g⟩

theorem mutation (h : ℝ) (hh : 0 ≤ h) :
    ¬ Real.sqrt ((5*10^28+1:ℕ):ℝ) ≥ 10^10*(h+200000) := by
  intro bad
  have a : (2:ℝ)*10^15 ≤ Real.sqrt ((5*10^28+1:ℕ):ℝ) := by linarith only [bad,hh]
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*10^15) a 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at z
  norm_num at z
#print axioms positive_control
#print axioms mutation

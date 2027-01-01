import Seeds

namespace Corner
open VertexQuestion
set_option maxHeartbeats 2400000

theorem nine : Realized 9 37 := by
  have p := (seed9.turn wholeZero (wholeNat 37)).turn wholeZero (wholeNat 37)
  refine normalize p (by decide) ?_ 2 1 3 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [X9,Y9] <;> norm_num
  all_goals simp [X9,Y9]

theorem eleven : Realized 11 109 := by
  have p := seed11.turn wholeZero (wholeNat 70)
  refine normalize p (by decide) ?_ 7 5 2 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [X11,Y11] <;> norm_num
  all_goals simp [X11,Y11]

/-- (x,y) ↦ (61−y,x). The origin is (0,61) in the original coordinates.
    The two incidences are with P₁ and P₂. -/
theorem firstA : Ready 10 56 37 := by
  have p := ((seed9.turn wholeZero (wholeNat 37)).turn wholeZero (wholeNat 37)).turn
      (wholeNat 24) (wholeNat 37)
  have h := p.attach 1 2 (by simp [X9]) (by simp [X9,Y9])
  refine ⟨_,_,h,?_,⟨0,rfl,rfl⟩,⟨Fin.succ 7,?_⟩,⟨Fin.succ 2,?_⟩⟩
  · intro i
    refine Fin.cases (by norm_num) (fun j => ?_) i
    simp only [front_succ]
    fin_cases j <;> simp [X9,Y9] <;> norm_num
  all_goals rw [front_succ]; simp [X9,Y9] <;> norm_num

/-- (x,y) ↦ (x+82,y). The origin is (−82,0) in the original coordinates.
    The two incidences are with P₇ and P₀. -/
theorem firstB : Ready 12 152 109 := by
  have p := seed11.shift (wholeNat 82)
  have h := p.attach 7 0 (by simp [Y11]) (by simp [X11,Y11])
  refine ⟨_,_,h,?_,⟨0,rfl,rfl⟩,⟨Fin.succ 2,?_⟩,⟨Fin.succ 5,?_⟩⟩
  · intro i
    refine Fin.cases (by norm_num) (fun j => ?_) i
    simp only [front_succ]
    fin_cases j <;> simp [X11,Y11] <;> norm_num
  all_goals rw [front_succ]; simp [X11,Y11] <;> norm_num

end Corner

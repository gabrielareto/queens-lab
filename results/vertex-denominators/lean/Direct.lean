import Answer

namespace Corner
open VertexQuestion
set_option maxHeartbeats 4800000

/- A third realization, using Table 3 without a preparatory step. -/
def X10 : Fin 10 → ℝ := fun i => ((![19,19,0,0,56,8,8,5,5,12] : Fin 10 → ℕ) i : ℝ)
def Y10 : Fin 10 → ℝ := fun i => ((![0,26,29,19,37,29,37,26,24,19] : Fin 10 → ℕ) i : ℝ)

theorem seed10 : Shape X10 Y10 := by
  constructor
  · intro u v h
    have c00 := h.col 0 1 (by simp [X10])
    have c01 := h.col 2 3 (by simp [X10])
    have c02 := h.col 5 6 (by simp [X10])
    have c03 := h.col 7 8 (by simp [X10])
    have c10 := h.row 1 7 (by simp [Y10])
    have c11 := h.row 2 5 (by simp [Y10])
    have c12 := h.row 3 9 (by simp [Y10])
    have c13 := h.row 4 6 (by simp [Y10])
    have c20 := h.dif 0 4 (by simp [X10,Y10]; norm_num)
    have c21 := h.dif 1 9 (by simp [X10,Y10]; norm_num)
    have c22 := h.dif 2 6 (by simp [X10,Y10]; norm_num)
    have c23 := h.dif 3 8 (by simp [X10,Y10]; norm_num)
    have c24 := h.dif 5 7 (by simp [X10,Y10]; norm_num)
    have c30 := h.sum 0 3 (by simp [X10,Y10])
    have c31 := h.sum 1 6 (by simp [X10,Y10]; norm_num)
    have c32 := h.sum 2 8 (by simp [X10,Y10]; norm_num)
    have c33 := h.sum 7 9 (by simp [X10,Y10]; norm_num)
    refine ⟨u 2,v 0,(u 4 - u 2)/56,?_⟩
    intro i
    fin_cases i <;> constructor <;> simp [X10,Y10] <;> linarith
  · intro t h _
    obtain ⟨i,hi⟩ := h 0 2
    obtain ⟨j,hj⟩ := h 4 2
    simp [X10] at hi hj
    refine ⟨3*i-j, ?_⟩
    push_cast
    linarith
  · exact fun _ => ⟨wholeNat _, wholeNat _⟩

theorem directStart : Ready 10 56 37 := by
  have p := (seed10.turn wholeZero (wholeNat 56)).turn wholeZero (wholeNat 37)
  refine ⟨_,_,p,?_,⟨4,?_,?_⟩,⟨2,?_⟩,⟨0,?_⟩⟩
  · intro i
    fin_cases i <;> simp [X10,Y10] <;> norm_num
  all_goals simp [X10,Y10]

theorem direct (n : ℕ) : Realized (9+n) (seq 37 56 n) :=
  allSizes nine directStart (by decide) (by decide) n

end Corner

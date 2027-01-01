import Normalize
import Queens9Vertex
import Queens11Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Corner
open VertexQuestion
set_option maxHeartbeats 3200000

/- A correction by translations and a multiple of the known configuration
   leaves all its incidences intact. This lets us invoke the two affine
   uniqueness lemmas at the original fixations, even when the unknown
   configuration has zero scale. -/
theorem adjust {n : ℕ} {x y u v : Fin n → ℝ} (h : Inc x y u v) (a b k : ℝ) :
    Inc x y (fun i => u i - a + k * x i) (fun i => v i - b + k * y i) := by
  constructor
  · intro i j e
    rw [h.col i j e, e]
  · intro i j e
    rw [h.row i j e, e]
  · intro i j e
    linarith only [h.dif i j e, congrArg (fun z => k * z) e]
  · intro i j e
    linarith only [h.sum i j e, congrArg (fun z => k * z) e]

def X9 : Fin 9 → ℝ := fun i => ((![24,0,37,24,14,14,18,18,21] : Fin 9 → ℕ) i : ℝ)
def Y9 : Fin 9 → ℝ := fun i => ((![27,23,24,37,23,37,27,5,24] : Fin 9 → ℕ) i : ℝ)

theorem seed9 : Shape X9 Y9 := by
  constructor
  · intro u v h
    let a := u 1
    let b := v 3 - (u 2 - u 1)
    let k := (1 - (u 2 - u 1)) / 37
    let U := fun i => u i - a + k * X9 i
    let V := fun i => v i - b + k * Y9 i
    have e : Inc X9 Y9 U V := adjust h a b k
    have fixed : Queens9.C (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) (U 8)
      (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8) := by
      refine ⟨e.col 5 4 (by simp [X9]),
              e.col 7 6 (by simp [X9]),
              e.col 0 3 (by simp [X9]),
              e.row 3 5 (by simp [Y9]),
              e.row 8 2 (by simp [Y9]),
              e.row 1 4 (by simp [Y9]),
              e.row 6 0 (by simp [Y9]),
              e.dif 1 5 (by simp [X9,Y9]; norm_num),
              e.dif 2 7 (by simp [X9,Y9]; norm_num),
              e.dif 4 6 (by simp [X9,Y9]; norm_num),
              e.dif 8 0 (by simp [X9,Y9]; norm_num),
              e.sum 0 5 (by simp [X9,Y9]; norm_num),
              e.sum 8 6 (by simp [X9,Y9]; norm_num),
              e.sum 1 7 (by simp [X9,Y9]; norm_num),
              e.sum 2 3 (by simp [X9,Y9]; norm_num), ?_, ?_, ?_⟩ <;>
        simp [U,V,a,b,k,X9,Y9]
    obtain ⟨hu0,hu1,hu2,hu3,hu4,hu5,hu6,hu7,hu8,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8⟩ := Queens9.unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fixed
    have f0 : ∀ i, U i = X9 i / 37 := by
      intro i
      fin_cases i
      · simpa [X9] using hu0
      · simpa [X9] using hu1
      · simpa [X9] using hu2
      · simpa [X9] using hu3
      · simpa [X9] using hu4
      · simpa [X9] using hu5
      · simpa [X9] using hu6
      · simpa [X9] using hu7
      · simpa [X9] using hu8
    have f1 : ∀ i, V i = Y9 i / 37 := by
      intro i
      fin_cases i
      · simpa [Y9] using hv0
      · simpa [Y9] using hv1
      · simpa [Y9] using hv2
      · simpa [Y9] using hv3
      · simpa [Y9] using hv4
      · simpa [Y9] using hv5
      · simpa [Y9] using hv6
      · simpa [Y9] using hv7
      · simpa [Y9] using hv8
    refine ⟨a,b,1/37-k, fun i => ?_⟩
    have g := f0 i
    have l := f1 i
    unfold U at g
    unfold V at l
    constructor <;> linarith only [g,l]
  · intro t h _
    obtain ⟨i,hi⟩ := h 0 1
    obtain ⟨j,hj⟩ := h 2 1
    simp [X9] at hi hj
    refine ⟨17*i - 11*j, ?_⟩
    push_cast
    linarith
  · exact fun _ => ⟨wholeNat _, wholeNat _⟩

def X11 : Fin 11 → ℝ := fun i => ((![0,0,70,70,27,27,36,36,38,38,19] : Fin 11 → ℕ) i : ℝ)
def Y11 : Fin 11 → ℝ := fun i => ((![82,36,34,66,55,109,34,0,36,66,55] : Fin 11 → ℕ) i : ℝ)

theorem seed11 : Shape X11 Y11 := by
  constructor
  · intro u v h
    let a := u 0
    let b := v 7
    let k := (1 - (v 5 - v 7)) / 109
    let U := fun i => u i - a + k * X11 i
    let V := fun i => v i - b + k * Y11 i
    have e : Inc X11 Y11 U V := adjust h a b k
    have fixed : Queens11.C (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) (U 8) (U 9) (U 10)
      (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8) (V 9) (V 10) := by
      refine ⟨e.col 1 0 (by simp [X11]),
              e.col 3 2 (by simp [X11]),
              e.col 5 4 (by simp [X11]),
              e.col 7 6 (by simp [X11]),
              e.col 9 8 (by simp [X11]),
              e.row 10 4 (by simp [Y11]),
              e.row 2 6 (by simp [Y11]),
              e.row 8 1 (by simp [Y11]),
              e.row 9 3 (by simp [Y11]),
              e.dif 0 5 (by simp [X11,Y11]; norm_num),
              e.dif 2 7 (by simp [X11,Y11]; norm_num),
              e.dif 4 9 (by simp [X11,Y11]; norm_num),
              e.dif 6 8 (by simp [X11,Y11]; norm_num),
              e.dif 10 1 (by simp [X11,Y11]; norm_num),
              e.sum 1 7 (by simp [X11,Y11]),
              e.sum 10 8 (by simp [X11,Y11]; norm_num),
              e.sum 3 5 (by simp [X11,Y11]; norm_num),
              e.sum 2 9 (by simp [X11,Y11]; norm_num),
              e.sum 0 4 (by simp [X11,Y11]; norm_num), ?_, ?_, ?_⟩ <;>
        simp [U,V,a,b,k,X11,Y11]
    obtain ⟨hu0,hu1,hu2,hu3,hu4,hu5,hu6,hu7,hu8,hu9,hu10,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9,hv10⟩ := Queens11.unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fixed
    have f0 : ∀ i, U i = X11 i / 109 := by
      intro i
      fin_cases i
      · simpa [X11] using hu0
      · simpa [X11] using hu1
      · simpa [X11] using hu2
      · simpa [X11] using hu3
      · simpa [X11] using hu4
      · simpa [X11] using hu5
      · simpa [X11] using hu6
      · simpa [X11] using hu7
      · simpa [X11] using hu8
      · simpa [X11] using hu9
      · simpa [X11] using hu10
    have f1 : ∀ i, V i = Y11 i / 109 := by
      intro i
      fin_cases i
      · simpa [Y11] using hv0
      · simpa [Y11] using hv1
      · simpa [Y11] using hv2
      · simpa [Y11] using hv3
      · simpa [Y11] using hv4
      · simpa [Y11] using hv5
      · simpa [Y11] using hv6
      · simpa [Y11] using hv7
      · simpa [Y11] using hv8
      · simpa [Y11] using hv9
      · simpa [Y11] using hv10
    refine ⟨a,b,1/109-k, fun i => ?_⟩
    have g := f0 i
    have l := f1 i
    unfold U at g
    unfold V at l
    constructor <;> linarith only [g,l]
  · intro t h _
    obtain ⟨i,hi⟩ := h 2 0
    obtain ⟨j,hj⟩ := h 4 0
    simp [X11] at hi hj
    refine ⟨13*j - 5*i, ?_⟩
    push_cast
    linarith
  · exact fun _ => ⟨wholeNat _, wholeNat _⟩

end Corner

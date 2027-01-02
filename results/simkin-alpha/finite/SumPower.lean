import Quadrature

namespace GridRule
open Finset

/-- The two endpoint rectangles bound the change in the power primitive. -/
theorem power_bracket {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    x^j * (y - x) * ((j:ℚ) + 1) ≤ y^(j+1) - x^(j+1) ∧
    y^(j+1) - x^(j+1) ≤ y^j * (y - x) * ((j:ℚ) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have gap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (j+1))
      (sub_nonneg.mpr hxy)
    have low := mul_le_mul_of_nonneg_left ih.1 hx
    have high := mul_le_mul_of_nonneg_left ih.2 (hx.trans hxy)
    simp only [Nat.cast_succ, pow_succ] at gap low high ⊢
    exact ⟨by linarith only [low, gap], by linarith only [high, gap]⟩

private theorem grid_cell {x u y m : ℚ} (hx : 0 ≤ x) (hxu : x ≤ u) (huy : u ≤ y)
    (hm : 0 ≤ m) (hstep : y - x = 1/m) (j : ℕ) :
    |u^j / m - (y^(j+1) / ((j:ℚ)+1) - x^(j+1) / ((j:ℚ)+1))| ≤
      y^j / m - x^j / m := by
  have h := power_bracket hx (hxu.trans huy) j
  rw [hstep, mul_one_div, mul_one_div] at h
  have hj : (0 : ℚ) < j + 1 := by positivity
  rw [← sub_div]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx.trans hxu) huy j) hm)
    ((le_div_iff₀ hj).mpr h.1), sub_le_sub
    ((div_le_iff₀ hj).mpr h.2)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxu j) hm)⟩

/-- The error for a single monomial on any uniformly shifted grid in the unit interval. -/
theorem grid_power_bound {m : ℕ} (hm : 0 < m) (t : ℚ) (ht : 0 ≤ t) (hu : t ≤ 1) (j : ℕ) :
    |(∑ i : Fin m, (((i.val:ℚ)+t)/m)^j) / m - 1 / ((j:ℚ)+1)| ≤ 1 / (m:ℚ) := by
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  let F (i : ℕ) := ((i:ℚ)/m)^(j+1) / ((j:ℚ)+1)
  let G (i : ℕ) := ((i:ℚ)/m)^j / m
  have hF : ∑ i ∈ range m, (F (i+1) - F i) = 1 / ((j:ℚ)+1) := by
    rw [sum_range_sub]
    simp [F, hm'.ne']
  rw [Fin.sum_univ_eq_sum_range (fun i => (((i:ℚ)+t)/m)^j) m, sum_div,
    ← hF, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (b := ∑ i ∈ range m, (G (i+1) - G i)) (sum_le_sum ?_) ?_
  · intro i _
    dsimp only [F, G]
    refine grid_cell (by positivity) ?_ ?_ hm'.le ?_ j
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ht) hm'.le
    · rw [Nat.cast_succ]
      exact div_le_div_of_nonneg_right (add_le_add_right hu _) hm'.le
    · rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  · rw [sum_range_sub]
    have hG : G m = 1 / (m:ℚ) := by simp [G, hm'.ne']
    rw [hG]
    exact sub_le_self _ (by dsimp only [G]; positivity)

/-- The shifted uniform grid average approximates the polynomial integral with
error at most the sum of absolute coefficients divided by the grid size. -/
theorem grid_bound {m : ℕ} (hm : 0 < m) (t : ℚ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (n : ℕ) (c : ℕ → ℚ) :
    |(∑ i : Fin m, poly n c (((i.val:ℚ)+t)/m)) / m - integralPoly n c| ≤
      (∑ j ∈ range n, |c j|) / m := by
  unfold poly integralPoly
  rw [sum_comm, sum_div, ← sum_sub_distrib, sum_div (range n) (fun j => |c j|)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j _
  rw [← mul_sum, mul_div_assoc, ← mul_one_div (c j) ((j:ℚ)+1), ← mul_sub,
    abs_mul, ← mul_one_div |c j| (m:ℚ)]
  exact mul_le_mul_of_nonneg_left (grid_power_bound hm t ht hu j) (abs_nonneg _)

end GridRule

#print axioms GridRule.grid_power_bound
#print axioms GridRule.grid_bound

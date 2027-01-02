import Board

/-! Rational approximation to log on [1/6,6]. Reduce by powers of two to the
interval [2/3,4/3] where 288 terms suffice. The real remainder estimate uses
Mathlib's Real.abs_log_sub_add_sum_range_le. -/

namespace AlphaBoard
open Finset Real

def logTaylor (t : ℚ) : ℚ :=
  -(∑ i ∈ range 288, (1-t)^(i+1) / ((i:ℚ)+1))

def logShift (q : ℚ) : ℤ :=
  if q ≤ 1/3 then 2 else if q ≤ 2/3 then 1 else if q ≤ 4/3 then 0
  else if q ≤ 8/3 then -1 else if q ≤ 16/3 then -2 else -3

def logSeries (q : ℚ) : ℚ :=
  logTaylor (q * (2:ℚ)^logShift q) -
    (logShift q:ℚ) * (logTaylor (4/3) - logTaylor (2/3))

private theorem shift_bounds (q : ℚ) (hl : (1:ℚ)/6 ≤ q) (hu : q ≤ 6) :
    (2:ℚ)/3 ≤ q * (2:ℚ)^logShift q ∧
    q * (2:ℚ)^logShift q ≤ 4/3 ∧ |(logShift q : ℝ)| ≤ 3 := by
  unfold logShift
  split_ifs <;> norm_num <;> constructor <;> linarith

private theorem taylor_bound (t : ℚ) (hl : (2:ℚ)/3 ≤ t) (hu : t ≤ 4/3) :
    |Real.log (t:ℝ) - (logTaylor t:ℝ)| ≤ 1/10^137 := by
  have l : ((2/3:ℚ):ℝ) ≤ t := Rat.cast_le.mpr hl
  have u : (t:ℝ) ≤ ((4/3:ℚ):ℝ) := Rat.cast_le.mpr hu
  norm_num at l u
  have h : |1-(t:ℝ)| ≤ 1/3 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  have b := Real.abs_log_sub_add_sum_range_le
    (lt_of_le_of_lt h (by norm_num : (1:ℝ)/3 < 1)) 288
  rw [sub_sub_cancel] at b
  simp only [logTaylor, Rat.cast_neg, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
    Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, sub_neg_eq_add]
  rw [add_comm]
  apply b.trans
  calc
    _ ≤ ((1:ℝ)/3)^(288+1) / (2/3) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h _) (by norm_num)
        (by linarith only [h])
    _ ≤ _ := by
      rw [show 288+1 = (144:ℕ)+145 by decide, pow_add]
      norm_num

private theorem log_two_bound :
    |Real.log 2 - ((logTaylor (4/3) - logTaylor (2/3):ℚ):ℝ)| ≤ 2/10^137 := by
  have h := taylor_bound (4/3) (by norm_num) le_rfl
  have k := taylor_bound (2/3) le_rfl (by norm_num)
  have he : Real.log 2 = Real.log (((4/3:ℚ):ℝ)) - Real.log (((2/3:ℚ):ℝ)) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [he, Rat.cast_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h k).trans (by norm_num))

theorem log_enclosed (q : ℚ) (hl : (1:ℚ)/6 ≤ q) (hu : q ≤ 6) :
    |Real.log (q:ℝ) - (logSeries q : ℝ)| ≤ 1/10^135 := by
  obtain ⟨l, u, s⟩ := shift_bounds q hl hu
  have a := taylor_bound _ l u
  have b := mul_le_mul s log_two_bound (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  have pos : (0:ℝ) < q := by
    have := (Rat.cast_le (K:=ℝ)).mpr hl
    norm_num at this
    linarith
  have he : Real.log ((↑(q * (2:ℚ)^logShift q)):ℝ) =
      Real.log (q:ℝ) + (logShift q:ℝ) * Real.log 2 := by
    rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat, Real.log_mul pos.ne'
      (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
  have e : Real.log (q:ℝ) - (logSeries q : ℝ) =
      (Real.log ((↑(q * (2:ℚ)^logShift q)):ℝ) - (logTaylor (q * (2:ℚ)^logShift q) : ℝ)) -
      (logShift q:ℝ) * (Real.log 2 - ((logTaylor (4/3) - logTaylor (2/3):ℚ):ℝ)) := by
    rw [he, logSeries, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
    ring
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add a b).trans (by norm_num))

end AlphaBoard
#print axioms AlphaBoard.log_enclosed

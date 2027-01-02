import Local

namespace AlphaBoard.Pieces
open Set

/-- A bound on the derivative residual and a single value at zero control
the log approximation on the whole closed unit interval. -/
theorem log_contact (P G P' G' : ℝ → ℝ)
    (hP : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt P (P' t) t)
    (hG : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt G (G' t) t)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, 1/6 ≤ P t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, |P t * G' t - P' t| ≤ 1/10^144)
    (h0 : |Real.log (P 0) - G 0| ≤ 1/10^143)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Real.log (P x) - G x| ≤ 1/10^142 := by
  let E (t : ℝ) := Real.log (P t) - G t
  let D (t : ℝ) := P' t / P t - G' t
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < P t :=
    lt_of_lt_of_le (by norm_num) (hl t ht)
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt E (D t) (Icc (0:ℝ) 1) t :=
    (((hP t ht).log (hp t ht).ne').sub (hG t ht)).hasDerivWithinAt
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖D t‖ ≤ 6/10^144 := by
    have eq : D t = (P' t - P t * G' t) / P t := by
      rw [sub_div, mul_div_cancel_left₀ _ (hp t ht).ne']
    rw [eq, Real.norm_eq_abs, abs_div, abs_of_pos (hp t ht), abs_sub_comm,
      div_le_iff₀ (hp t ht)]
    exact (hr t ht).trans (by linarith only [hl t ht])
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    he hd (left_mem_Icc.mpr zero_le_one) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at h
  have h1 : |E x - E 0| ≤ 6/10^144 := h.trans (mul_le_of_le_one_right (by positivity) hx.2)
  have hs : |E x - 0| ≤ 6/10^144 + 1/10^143 :=
    (abs_sub_le (E x) (E 0) 0).trans (add_le_add h1 (by rw [sub_zero]; exact h0))
  rw [sub_zero] at hs
  exact hs.trans (by norm_num)

end AlphaBoard.Pieces

#print axioms AlphaBoard.Pieces.log_contact

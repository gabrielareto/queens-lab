import Board

/-! A finite correction for rows and columns. The product grid carries mass 1/n
per row and each cell variable is an actual allocation, not a density. -/

noncomputable section
namespace AlphaBoard
open Finset Real QD.Queens QD.Queens.StartFit
variable {n : ℕ}

/-- The exact identity keeps the cancellation of the cross terms in the correction. -/
theorem fix_energy {u : Fin n → Fin n → ℝ} {r c : Fin n → ℝ} {e : ℝ}
    (hu : ∀ i j, (n:ℝ) * u i j = -r i - c j + e)
    (hr : ∀ i, ∑ j, u i j = -r i)
    (hc : ∀ j, ∑ i, u i j = -c j)
    (he : (∑ i, r i) = (n:ℝ)*e) :
    (n:ℝ) * (∑ i, ∑ j, (u i j)^2) =
      (∑ i, (r i)^2) + (∑ j, (c j)^2) - (n:ℝ)*e^2 := by
  have er : (∑ i, ∑ j, -r i * u i j) = ∑ i, (r i)^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, hr]
    ring
  have ec : (∑ i, ∑ j, -c j * u i j) = ∑ j, (c j)^2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, hc]
    ring
  have ee : (∑ i, ∑ j, e * u i j) = -((n:ℝ) * e^2) := by
    simp only [← mul_sum, hr, sum_neg_distrib, he]
    ring
  calc
    _ = ∑ i, ∑ j, (-r i * u i j + -c j * u i j + e * u i j) := by
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sq, ← mul_assoc, hu]
      ring
    _ = _ := by
      simp only [sum_add_distrib, er, ec, ee, sub_eq_add_neg]

/-- Simultaneous axial repair with a pointwise allowance and a squared error budget. -/
theorem matrix_fix (hn : 0 < (n : ℝ)) (z : Label n → ℝ) (h : Tests z) :
    ∃ u : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, (cell z i j + u i j) = 1) ∧
      (∀ j, ∑ i, (cell z i j + u i j) = 1) ∧
      (∀ i j, 77/1000 ≤ n * cell z i j ∧ 77/1000 ≤ n * (cell z i j + u i j)) ∧
      (∑ i, ∑ j, (u i j)^2) ≤ 2/10^130 ∧
      (∀ i j, |u i j| ≤ (1/30000)/(n:ℝ)) := by
  let e := (∑ i, rowErr z i) / (n:ℝ)
  let u := fun i j => (-rowErr z i - colErr z j + e) / (n:ℝ)
  have he : (∑ i, rowErr z i) = (n:ℝ) * e :=
    (mul_div_cancel₀ _ hn.ne').symm
  have he' : (∑ j, colErr z j) = (n:ℝ) * e := by
    rw [← he]
    simp only [colErr, rowErr, sum_sub_distrib]
    rw [sum_comm]
  have hu (i j) : (n:ℝ)*u i j = -rowErr z i - colErr z j + e :=
    mul_div_cancel₀ _ hn.ne'
  have hr (i) : ∑ j, u i j = -rowErr z i := by
    apply mul_left_cancel₀ hn.ne'
    rw [mul_sum]
    simp only [hu, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, he']
    ring
  have hc (j) : ∑ i, u i j = -colErr z j := by
    apply mul_left_cancel₀ hn.ne'
    rw [mul_sum]
    simp only [hu, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_neg_distrib, he]
    ring
  have ae : |e| ≤ 1/100000 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    calc
      _ = |∑ i, rowErr z i| := by rw [he, abs_mul, abs_of_pos hn]
      _ ≤ ∑ i, |rowErr z i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (1/100000:ℝ) := sum_le_sum fun i _ => h.r i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have au (i j) : |(n:ℝ)*u i j| ≤ 1/30000 := by
    rw [hu]
    obtain ⟨ri, ri'⟩ := abs_le.mp (h.r i)
    obtain ⟨cj, cj'⟩ := abs_le.mp (h.c j)
    obtain ⟨em, em'⟩ := abs_le.mp ae
    apply abs_le.mpr
    constructor <;> linarith only [ri, ri', cj, cj', em, em']
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, hr, rowErr]
    ring
  · intro j
    rw [sum_add_distrib, hc, colErr]
    ring
  · intro i j
    rw [mul_add]
    constructor <;> linarith only [h.cell i j, (abs_le.mp (au i j)).1]
  · apply (mul_le_mul_iff_right₀ hn).mp
    rw [fix_energy hu hr hc he]
    linarith only [h.r2, h.c2, mul_nonneg hn.le (sq_nonneg e)]
  · intro i j
    apply (le_div_iff₀ hn).mpr
    have H := au i j
    rw [abs_mul, abs_of_pos hn, mul_comm] at H
    exact H

end AlphaBoard
#print axioms AlphaBoard.fix_energy
#print axioms AlphaBoard.matrix_fix

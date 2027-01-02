import SumPower

/-! Replace a partition of a finite average by weighted inner quadrature.
The samples on each piece may carry a uniform additive error. -/
namespace GridRule
open Finset
set_option exponentiation.threshold 600

/-- A segment contributes a grid error once, irrespective of its size.
Empty segments have zero contribution on the left. -/
theorem inner_segment {m : ℕ} (f : Fin m → ℚ) (t : ℚ) (c : ℕ → ℚ) {η : ℚ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hc : (∑ k ∈ range 160, |c k|) ≤ 625)
    (hf : ∀ i, |f i - poly 160 c (((i.val:ℚ)+t)/m)| ≤ η) :
    |(∑ i, f i) - (m:ℚ) * average innerRule (poly 160 c)| ≤
      (m:ℚ) * η + 625 * (1 + (m:ℚ) * (258/(L:ℚ))) := by
  let g (i : Fin m) := poly 160 c (((i.val:ℚ)+t)/m)
  have samples : |(∑ i, f i) - ∑ i, g i| ≤ (m:ℚ)*η := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=univ) (fun i _ => hf i)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have grid : |(∑ i, g i) - (m:ℚ)*integralPoly 160 c| ≤ 625 := by
    by_cases hz : m = 0
    · subst m
      rw [Fin.sum_univ_zero, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
      norm_num
    have hm := Nat.pos_of_ne_zero hz
    have p : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
    have h := mul_le_mul_of_nonneg_left (grid_bound hm t ht hu 160 c) p.le
    rw [mul_div_cancel₀ _ p.ne'] at h
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, mul_sub, mul_div_cancel₀ _ p.ne'] at h
    exact h.trans hc
  have rule : |(m:ℚ)*integralPoly 160 c - (m:ℚ)*average innerRule (poly 160 c)| ≤
      (m:ℚ) * (625 * (258/(L:ℚ))) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((inner_bound c).trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)
  apply (abs_sub_le _ (∑ i, g i) _).trans
  apply (add_le_add samples ((abs_sub_le _ ((m:ℚ)*integralPoly 160 c) _).trans
    (add_le_add grid rule))).trans
  exact le_of_eq (by ring)

/-- The equivalence lists every index exactly once. Shifts may differ between
segments, and no positive lower bound on individual lengths is required. -/
theorem inner_sum {ι : Type*} [Fintype ι] {n : ℕ} (f : Fin n → ℚ)
    (m : ι → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (t : ι → ℚ) (c : ι → ℕ → ℚ) {η : ℚ} (hη : 0 ≤ η)
    (ht : ∀ j, 0 ≤ t j) (hu : ∀ j, t j ≤ 1)
    (hc : ∀ j, (∑ k ∈ range 160, |c j k|) ≤ 625)
    (hf : ∀ j (i : Fin (m j)), |f (e ⟨j,i⟩) -
      poly 160 (c j) (((i.val:ℚ)+t j)/(m j))| ≤ η) :
    |(∑ i, f i)/(n:ℚ) -
      (∑ j, (m j:ℚ)*average innerRule (poly 160 (c j)))/(n:ℚ)| ≤
      η + 625*((Fintype.card ι:ℚ) / (n:ℚ) + 258/(L:ℚ)) := by
  by_cases hz : n = 0
  · subst n
    rw [Nat.cast_zero, div_zero, div_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hn : (0:ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have total : (∑ j, (m j:ℚ)) = n := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sigma, Fintype.card_fin] at h
    exact_mod_cast h
  rw [← e.sum_comp f, Fintype.sum_sigma, div_sub_div_same, abs_div, abs_of_pos hn,
    div_le_iff₀ hn, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) (fun j _ =>
    inner_segment (fun i => f (e ⟨j,i⟩)) (t j) (c j) (ht j) (hu j) (hc j) (hf j))).trans
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← sum_mul, total]
  exact le_of_eq (by field_simp)

end GridRule
#print axioms GridRule.inner_segment
#print axioms GridRule.inner_sum

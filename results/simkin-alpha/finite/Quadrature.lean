import MomentError
import Rules129
namespace GridRule
open Finset
set_option exponentiation.threshold 600

/-- Power basis on the unit interval. The index bound is exclusive. -/
def poly (n : ℕ) (c : ℕ → ℚ) (x : ℚ) : ℚ :=
  ∑ j ∈ range n, c j * x^j

def integralPoly (n : ℕ) (c : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range n, c j / ((j:ℚ)+1)

theorem swap (r : Nodes) (n : ℕ) (c : ℕ → ℚ) :
    average r (poly n c) =
    ∑ j ∈ range n, c j * average r (fun x => x^j) := by
  induction r with
  | nil =>
    change (0 : ℚ) = ∑ j ∈ range n, c j * (0 : ℚ)
    simp only [mul_zero, Finset.sum_const_zero]
  | cons p ps ih =>
    change (p.2:ℚ)/L * poly n c ((p.1:ℚ)/L) + average ps (poly n c) = _
    rw [ih]
    simp only [poly,Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change (p.2:ℚ)/L * (c j * ((p.1:ℚ)/L)^j) + c j * average ps (fun x => x^j) =
      c j * ((p.2:ℚ)/L * ((p.1:ℚ)/L)^j + average ps (fun x => x^j))
    ring

theorem poly_bound {r : Nodes} {n : ℕ}
    (ht : shape r = true ∧ (List.range n).all (check r) = true) (c : ℕ → ℚ) :
    |average r (poly n c) - integralPoly n c| ≤
      (∑ j ∈ range n, |c j|) * (258/(L:ℚ)) := by
  rw [swap, integralPoly, ← sum_sub_distrib, sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j hj
  have H := moment_error (j:=j) ht.1 ((List.all_eq_true.mp ht.2) _
    (List.mem_range.mpr (Finset.mem_range.mp hj)))
  convert mul_le_mul_of_nonneg_left H (abs_nonneg (c j)) using 1
  rw [← abs_mul, mul_sub, mul_one_div]

theorem inner_bound (c : ℕ → ℚ) :
    |average innerRule (poly 160 c) - integralPoly 160 c| ≤
      (∑ j ∈ range 160, |c j|) * (258/(L:ℚ)) :=
  poly_bound innerRule_checks c

theorem outer_bound (c : ℕ → ℚ) :
    |average outerRule (poly 427 c) - integralPoly 427 c| ≤
      (∑ j ∈ range 427, |c j|) * (258/(L:ℚ)) :=
  poly_bound outerRule_checks c

end GridRule
#print axioms GridRule.inner_bound
#print axioms GridRule.outer_bound

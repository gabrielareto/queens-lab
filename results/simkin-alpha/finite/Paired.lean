import Local

/-! Exact averages of signed tabulated values under a two-to-one folding.
The first half reads the list in reverse, the second in forward order. -/
namespace AlphaBoard.Pieces
open Finset

def unit : ℕ := 10^144

def atPiece (xs : List ℤ) (i : ℕ) : ℚ :=
  ((xs[i]?.getD 0 : ℤ) : ℚ) / unit

def center (xs : List ℤ) : ℚ :=
  (xs.sum : ℚ) / ((xs.length : ℚ) * unit)

def paired (b : ℕ) (xs : List ℤ) (i : Fin (2*b)) : ℚ :=
  atPiece xs (if i.val < b then b-1-i.val else i.val-b)

private theorem piece_sum {b : ℕ} (xs : List ℤ) (h : xs.length = b) :
    (∑ i : Fin b, atPiece xs i.val) = (xs.sum : ℚ) / unit := by
  subst b
  have eq : (∑ i : Fin xs.length, xs[i.val]?.getD 0) = xs.sum := by
    calc
      _ = ∑ i : Fin xs.length, xs.get i := by
        apply sum_congr rfl
        intro i _
        rw [List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]
      _ = _ := by rw [← List.sum_ofFn, List.ofFn_get]
  unfold atPiece
  rw [← sum_div, ← Int.cast_sum, eq]

theorem paired_sum (b : ℕ) (xs : List ℤ) :
    (∑ i : Fin (2*b), paired b xs i) = 2 * ∑ i : Fin b, atPiece xs i.val := by
  unfold paired
  rw [two_mul, Fin.sum_univ_add, two_mul]
  congr 1
  · apply Fintype.sum_equiv Fin.revPerm
    intro i
    rw [Fin.val_castAdd, ite_eq_left i.isLt, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  · apply sum_congr rfl
    intro i _
    rw [Fin.val_natAdd, ite_eq_right (by omega : ¬ b + i.val < b), Nat.add_sub_cancel_left]

theorem paired_avg {b : ℕ} (xs : List ℤ) (h : xs.length = b) :
    (∑ i : Fin (2*b), paired b xs i) / ((2*b:ℕ):ℚ) = center xs := by
  rw [paired_sum, piece_sum xs h, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
  simp only [center, h, div_eq_mul_inv, mul_inv_rev, mul_assoc]

#check @paired_avg
#print axioms paired_sum
#print axioms paired_avg
end AlphaBoard.Pieces

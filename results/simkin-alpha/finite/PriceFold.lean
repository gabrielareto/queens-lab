import Check129

namespace AlphaBoard
open QD.Queens Finset

/-- Extend a diagonal family to a grid of length twice the board size. -/
def padded {n : ℕ} (f : Fin (2*n-1) → ℚ) (k : Fin (2*n)) : ℚ :=
  if h : k.val < 2*n-1 then f ⟨k.val,h⟩ else 0

theorem padded_sum {n : ℕ} (f : Fin (2*n-1) → ℚ) :
    ∑ k : Fin (2*n), padded (n:=n) f k = ∑ k, f k := by
  have h := Nat.sub_le (2*n) 1
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) f
    (padded (n:=n) f) ?_ ?_
  · intro k hk
    have out : ¬ k.val < 2*n-1 := fun hl => hk ⟨⟨k.val, hl⟩, Fin.ext rfl⟩
    exact dite_eq_right out
  · intro i
    simp only [padded, Fin.val_castLE, dite_eq_left i.isLt]

def axialLog {n : ℕ} (q : Label n → ℚ) (i : Fin n) : ℚ :=
  logSeries (q (rowTag i))

def diagLog {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n-1)) : ℚ :=
  logSeries (q (.inr (.inr k))) - q (.inr (.inr k))

/-- The two axes agree on a sampled table, as do the two diagonal families.
The padded diagonal mean uses denominator 2n, so its multiplier is four. -/
theorem price_fold {n : ℕ} (hn : 0 < n) (a b : List (List ℤ)) :
    let q := sample (n:=n) a b
    qvalue q = 5 - (∑ i, qrowErr q i)/(n:ℚ) - 2/(n:ℚ) +
      2*((∑ i, axialLog q i)/(n:ℚ)) +
      4*((∑ k : Fin (2*n), padded (n:=n) (diagLog q) k)/((2*n:ℕ):ℚ)) := by
  have hn' : (n:ℚ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only
  rw [padded_sum (n:=n)]
  simp only [qvalue, Fintype.sum_sum_type, qvac, qrowErr, axialLog, diagLog, rowTag,
    sample, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    mul_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

end AlphaBoard

#print axioms AlphaBoard.padded_sum
#print axioms AlphaBoard.price_fold

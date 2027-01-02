import Check129
namespace AlphaBoard
open QD.Queens
variable {n : ℕ}

def Close (n i j : ℕ) : Prop := gapNat i j * 10^24 ≤ n

def SmallChanges (q : Label n → ℚ) : Prop :=
  (∀ i j : Fin n, Close n i.val j.val → |q (rowTag i) - q (rowTag j)| ≤ 1/10^18) ∧
  (∀ i j : Fin n, Close n i.val j.val → |q (colTag i) - q (colTag j)| ≤ 1/10^18) ∧
  (∀ i j : Fin (2*n-1), Close n i.val j.val →
    |q (.inr (.inl i)) - q (.inr (.inl j))| ≤ 1/10^18) ∧
  (∀ i j : Fin (2*n-1), Close n i.val j.val →
    |q (.inr (.inr i)) - q (.inr (.inr j))| ≤ 1/10^18)

end AlphaBoard

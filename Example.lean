module

public import OddQueens.Join

/-!
Copy this file into a Lean 4.37.1 client. Replace the three proof inputs to
the final example as they become available. No assumption is registered as
a global premise. Import the proved library alone, never the challenge.
-/

open OddQueens OddQueens.Model

example (n : ℕ) (odd : Odd n) (big : 5*10^28 ≤ n) :
    ∃ t, largestRoot t ∧ BoardTest n t (loss n) := by
  obtain ⟨t, ht⟩ := root_exists
  exact ⟨t, ht, on_board n odd big t ht⟩

example (n : ℕ) (odd : Odd n) (big : 5*10^28 ≤ n)
    (packed : ℕ → ℕ → Prop)
    (pack : ∀ t h : ℝ, largestRoot t → test n t h → 0 < A250000 n →
      Coexist n (A250000 n) (A250000 n + 3) →
        ∃ w b : ℕ, packed w b ∧ 2 * A250000 n + 2 ≤ w + b ∧
          3 * A250000 n + 3 ≤ w + 2 * b)
    (realize : ∀ w b, packed w b →
      let s := min ((w + b) / 2) ((w + 2 * b) / 3)
      Coexist n s s) : a n ≤ A250000 n + 2 :=
  large_odd_of_surplus n odd big (surplus_of_packing n packed pack realize)

example (surplus : ∀ n : ℕ, Odd n → 5*10^28 ≤ n → DaviesSurplusAt n)
    (even : ∀ n : ℕ, 1 ≤ n → Even n → a n ≤ A250000 n + 2)
    (small : ∀ n : ℕ, 1 ≤ n → Odd n → n < 5*10^28 → a n ≤ A250000 n + 2) :
    ∀ n : ℕ, 1 ≤ n → a n ≤ A250000 n + 2 :=
  (all_iff_remaining surplus).mpr ⟨even, small⟩

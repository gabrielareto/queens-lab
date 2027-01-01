module

public import OddQueens.Bridge

@[expose] public section

/-!
# Connecting the entry bound to Kamenetsky's conjecture

All results using the surplus conclusion of Davies, *Peaceable Queens on
Odd Squares*, Proposition 5.1, take it as an explicit hypothesis. None
of the interface lemmas assumes the exact integer program.
-/

namespace OddQueens
set_option autoImplicit false
open OddQueens.Model (A250000 Coexist)
open OddQueens.Opt (maximum board_bound common_bound trim)

/-- A308632, including the zero convention. Definition by Sudharsan
Rajendiran, Left to Solve, statements/oeis-a308632.lean, here namespaced. -/
noncomputable def a (n : ℕ) : ℕ :=
  if A250000 n = 0 then 0 else sSup {k : ℕ | Coexist n (A250000 n) k}

/-- For positive common size, bounding every possible opponent is equivalent
to bounding the aggressor. At common size zero the entry is zero by convention. -/
theorem gap_iff (n : ℕ) :
    a n ≤ A250000 n + 2 ↔
      (0 < A250000 n → ∀ k : ℕ, Coexist n (A250000 n) k → k ≤ A250000 n + 2) := by
  by_cases z : A250000 n = 0
  · simp [a, z]
  have bounded : BddAbove {k : ℕ | Coexist n (A250000 n) k} :=
    ⟨n^2, fun _ hj => (board_bound hj).2⟩
  have inhabited : {k : ℕ | Coexist n (A250000 n) k}.Nonempty := ⟨_, maximum n⟩
  rw [a, ite_eq_right z]
  constructor
  · intro bound _ k feasible
    exact (le_csSup bounded feasible).trans bound
  · intro bound
    exact csSup_le inhabited (fun k hk => bound (Nat.pos_of_ne_zero z) k hk)

/-- The part of Proposition 5.1 needed at a fixed odd side. The caller
supplies the oddness and may restrict the proof to the large range. -/
def DaviesSurplusAt (n : ℕ) : Prop :=
  ∀ t h : ℝ, largestRoot t → test n t h →
    0 < A250000 n → ∀ k : ℕ, Coexist n (A250000 n) k → k ≤ A250000 n + 2

/-- A sufficient way to prove the surplus clause. Here `packed w b` can
mean existence of admissible data with those two counts. Under the entry
test, pack any forbidden pair after trimming to M and M+3. Then realize
the integer score on the same board size. The packed counts must satisfy
both prices simultaneously, even if the orientation has swapped the colours.
The two inputs below still need geometric proofs. -/
theorem surplus_of_packing (n : ℕ) (packed : ℕ → ℕ → Prop)
    (pack : ∀ t h : ℝ, largestRoot t → test n t h → 0 < A250000 n →
      Coexist n (A250000 n) (A250000 n + 3) →
        ∃ w b : ℕ, packed w b ∧ 2 * A250000 n + 2 ≤ w + b ∧
          3 * A250000 n + 3 ≤ w + 2 * b)
    (realize : ∀ w b : ℕ, packed w b →
      let s := min ((w + b) / 2) ((w + 2 * b) / 3)
      Coexist n s s) : DaviesSurplusAt n := by
  intro t h root cert pos k armies
  by_contra excess
  have forbidden : Coexist n (A250000 n) (A250000 n + 3) :=
    trim armies le_rfl (by omega)
  obtain ⟨w, b, good, price₁, price₂⟩ := pack t h root cert pos forbidden
  have cap : min ((w + b) / 2) ((w + 2 * b) / 3) ≤ A250000 n :=
    le_csSup (common_bound n) (realize w b good)
  omega

/-- Only the entry bound is supplied by the construction. -/
theorem large_odd_of_surplus (n : ℕ) (odd : Odd n) (big : 5*10^28 ≤ n)
    (surplus : DaviesSurplusAt n) : a n ≤ A250000 n + 2 := by
  obtain ⟨t, root⟩ := root_exists
  exact (gap_iff n).mpr (surplus t (loss n) root (uniform n odd big t root))

/-- Under the indicated surplus hypothesis, the remaining ranges are exactly
the positive even sides and the positive odd sides below the threshold. -/
theorem all_iff_remaining
    (surplus : ∀ n : ℕ, Odd n → 5*10^28 ≤ n → DaviesSurplusAt n) :
    (∀ n : ℕ, 1 ≤ n → a n ≤ A250000 n + 2) ↔
    (∀ n : ℕ, 1 ≤ n → Even n → a n ≤ A250000 n + 2) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → n < 5*10^28 → a n ≤ A250000 n + 2) := by
  constructor
  · intro all
    exact ⟨fun n pos _ => all n pos, fun n pos _ _ => all n pos⟩
  · rintro ⟨evens, small⟩ n pos
    rcases Nat.even_or_odd n with even | odd
    · exact evens n pos even
    rcases lt_or_ge n (5*10^28) with below | big
    · exact small n pos odd below
    exact large_odd_of_surplus n odd big (surplus n odd big)

/-- An external pair of functions can use the split by proving pointwise
equalities on the domain of the conjecture. -/
theorem transport (A M : ℕ → ℕ)
    (hA : ∀ n, 1 ≤ n → A n = a n) (hM : ∀ n, 1 ≤ n → M n = A250000 n) :
    (∀ n : ℕ, 1 ≤ n → A n ≤ M n + 2) ↔
    (∀ n : ℕ, 1 ≤ n → a n ≤ A250000 n + 2) := by
  constructor
  · intro bound n pos
    rw [← hA n pos, ← hM n pos]
    exact bound n pos
  · intro bound n pos
    rw [hA n pos, hM n pos]
    exact bound n pos

end OddQueens

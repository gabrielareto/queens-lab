module

public import OddQueens.Board

@[expose] public section

/- Trimming and extremum lemmas adapted from Anton Nazarov, Board.lean.
   See NOTICE. -/
open OddQueens.Model Finset
namespace OddQueens.Opt

variable {n w b t m : ℕ}

lemma trim (h : Coexist n w b) {i j : ℕ} (hi : i ≤ w) (hj : j ≤ b) :
    Coexist n i j := by
  obtain ⟨W, B, rfl, rfl, hp⟩ := h
  obtain ⟨U, hU, huc⟩ := exists_subset_card_eq hi
  obtain ⟨V, hV, hvc⟩ := exists_subset_card_eq hj
  exact ⟨U, V, huc, hvc, fun p hp' q hq => hp p (hU hp') q (hV hq)⟩

lemma board_bound (h : Coexist n w b) : w ≤ n^2 ∧ b ≤ n^2 := by
  obtain ⟨W, B, rfl, rfl, _⟩ := h
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    And.intro (card_le_univ W) (card_le_univ B)

lemma common_bound (n : ℕ) : BddAbove {m : ℕ | Coexist n m m} :=
  ⟨n^2, fun _ hj => (board_bound hj).1⟩

lemma maximum (n : ℕ) : Coexist n (A250000 n) (A250000 n) :=
  Nat.sSup_mem (s := {m : ℕ | Coexist n m m}) ⟨0, ∅, ∅, rfl, rfl, by simp⟩ (common_bound n)

end OddQueens.Opt

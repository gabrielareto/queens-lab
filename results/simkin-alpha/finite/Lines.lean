import Fiber
import PriceFold
import Panel

/-! Exact line means on the ordinary board. Use zero outside the diagonal
support, including at the extra index added for the folded average. -/
namespace AlphaBoard.Pieces
open Finset QD.Queens QD.Queens.StartFit

def body {n : ℕ} (q : Label n → ℚ) (i j : Fin n) : ℚ :=
  q (rowTag i) * q (colTag j) * q (.inr (.inl (diff (i,j)))) *
    q (.inr (.inr (QD.Queens.plus (i,j))))

def diagBody {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n)) (i : Fin n) : ℚ :=
  if h : i.val ≤ k.val ∧ k.val < i.val + n
  then body q i ⟨k.val - i.val, by omega⟩
  else 0

def offset {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n)) : ℚ :=
  padded (n:=n) (fun u => q (.inr (.inr u)) - 1) k

theorem row_formula {n : ℕ} (q : Label n → ℚ) (i : Fin n) :
    qrowErr q i = mean (body q i) + (-1) := by
  rw [mean, sum_div, ← sub_eq_add_neg]
  rfl

private theorem diag_slice {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n)) (i : Fin n) :
    (∑ j : Fin n, if i.val+j.val = k.val then body q i j else 0) = diagBody q k i := by
  unfold diagBody
  split
  · rename_i h
    let j : Fin n := ⟨k.val-i.val, by omega⟩
    have he : i.val+j.val = k.val := by dsimp [j]; omega
    rw [sum_eq_single_of_mem j (mem_univ j), ite_eq_left he]
    intro x _ hne
    exact ite_eq_right (fun hh => hne (Fin.ext (by omega)))
  · exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem diag_mean {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n)) (hk : k.val < 2*n-1) :
    qproject (qcell q) (.inr ⟨k.val,hk⟩) = mean (diagBody q k) := by
  rw [mean, sum_div]
  unfold qproject
  apply sum_congr rfl
  intro i _
  rw [← diag_slice q k i, sum_div]
  apply sum_congr rfl
  intro j _
  simp [labels, QD.Queens.plus, Fin.ext_iff, eq_comm, qcell, body, ite_div]

theorem diag_formula {n : ℕ} (q : Label n → ℚ) (k : Fin (2*n)) :
    padded (n:=n) (fun u => (qdiagErr q (.inr u))^2) k =
      (mean (diagBody q k) + offset q k)^2 := by
  unfold offset padded
  by_cases hk : k.val < 2*n-1
  · rw [dite_eq_left hk, dite_eq_left hk]
    dsimp only [qdiagErr, qvac]
    rw [diag_mean q k hk]
    ring
  · have he (i : Fin n) : diagBody q k i = 0 := by
      unfold diagBody
      exact dite_eq_right (by omega)
    rw [dite_eq_right hk, dite_eq_right hk]
    simp [mean, he]

#check @row_formula
#check @diag_formula
#print axioms row_formula
#print axioms diag_formula
end AlphaBoard.Pieces

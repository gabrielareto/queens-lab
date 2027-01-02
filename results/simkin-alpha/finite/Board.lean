import Audit
import Transport

noncomputable section
namespace AlphaBoard
open Finset Real QD.Queens QD.Queens.StartFit
variable {n : ℕ}

def cell (z : Label n → ℝ) (i j : Fin n) : ℝ := prices z (labels (i,j))
def vac (z : Label n → ℝ) (l : Diag n) : ℝ := exp (z (.inr l))
def project (u : Fin n → Fin n → ℝ) (l : Diag n) : ℝ :=
  ∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then u i j else 0
def rowErr (z : Label n → ℝ) (i : Fin n) : ℝ := (∑ j, cell z i j) - 1
def colErr (z : Label n → ℝ) (j : Fin n) : ℝ := (∑ i, cell z i j) - 1
def diagErr (z : Label n → ℝ) (l : Diag n) : ℝ := vac z l + project (cell z) l - 1

structure Repair (z : Label n → ℝ) (u : Fin n → Fin n → ℝ) (v : Diag n → ℝ) : Prop where
  row : ∀ i, ∑ j, (cell z i j + u i j) = 1
  col : ∀ j, ∑ i, (cell z i j + u i j) = 1
  diag : ∀ l, vac z l + v l + project (fun i j => cell z i j + u i j) l = 1
  cellmin : ∀ i j, 77/1000 ≤ n * cell z i j ∧ 77/1000 ≤ n * (cell z i j + u i j)
  vacmin : ∀ l, 173/1000 ≤ vac z l ∧ 173/1000 ≤ vac z l + v l
  cell2 : (∑ i, ∑ j, (u i j)^2) ≤ 2/10^130
  vac2 : (∑ l, (v l)^2) ≤ (n:ℝ) * (5/10^130)

structure Tests (z : Label n → ℝ) : Prop where
  r2 : (∑ i, (rowErr z i)^2) ≤ (n:ℝ)/10^130
  c2 : (∑ j, (colErr z j)^2) ≤ (n:ℝ)/10^130
  p2 : (∑ l, (diagErr z l)^2) ≤ (n:ℝ)/10^134
  r : ∀ i, |rowErr z i| ≤ 1/100000
  c : ∀ j, |colErr z j| ≤ 1/100000
  p : ∀ l, |diagErr z l| ≤ 1/100000
  cell : ∀ i j, 771/10000 ≤ n * AlphaBoard.cell z i j
  vac : ∀ l, 1731/10000 ≤ AlphaBoard.vac z l
end AlphaBoard

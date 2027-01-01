module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

/- Board definitions by Sudharsan Rajendiran, Left to Solve, A308632.
   Imports narrowed. Only the definitions used in this development are retained. -/
namespace OddQueens.Model

/-- Squares `p` and `q` share a row, column, diagonal or antidiagonal (or are equal). -/
def OnLine {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ ((p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2) ∨ ((p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)

/-- `w` white and `b` black queens can coexist peaceably on the `n X n` board. -/
def Coexist (n w b : ℕ) : Prop :=
  ∃ W B : Finset (Fin n × Fin n), W.card = w ∧ B.card = b ∧ ∀ p ∈ W, ∀ q ∈ B, ¬ OnLine p q

/-- A250000(n): the maximum `m` such that `m` white and `m` black queens coexist peaceably. -/
noncomputable def A250000 (n : ℕ) : ℕ := sSup {m : ℕ | Coexist n m m}

end OddQueens.Model

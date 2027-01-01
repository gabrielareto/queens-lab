import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Fib.Basic

/- A specification using the active hyperplanes of the closed unit board.
   The quantified comparison (u,v) ranges over all real points. -/
namespace VertexQuestion

def Vertex {q : ℕ} (x y : Fin q → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1) ∧
  ∀ u v : Fin q → ℝ,
    (∀ i j, x i = x j → u i = u j) →
    (∀ i j, y i = y j → v i = v j) →
    (∀ i j, x i - y i = x j - y j → u i - v i = u j - v j) →
    (∀ i j, x i + y i = x j + y j → u i + v i = u j + v j) →
    (∀ i, x i = 0 → u i = 0) → (∀ i, x i = 1 → u i = 1) →
    (∀ i, y i = 0 → v i = 0) → (∀ i, y i = 1 → v i = 1) →
    u = x ∧ v = y

def Clears {q : ℕ} (x y : Fin q → ℝ) (d : ℕ) : Prop :=
  ∀ i, (∃ m : ℤ, (d : ℝ) * x i = m) ∧ (∃ m : ℤ, (d : ℝ) * y i = m)

def Realized (q d : ℕ) : Prop :=
  ∃ x y : Fin q → ℝ, Vertex x y ∧ 0 < d ∧ Clears x y d ∧
    ∀ e : ℕ, 0 < e → Clears x y e → d ≤ e

def FirstQuestion (q : ℕ) : Prop :=
  ∃ d : ℕ, Nat.fib q < d ∧ Realized q d

end VertexQuestion

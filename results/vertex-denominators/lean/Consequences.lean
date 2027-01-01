import Verification

namespace Corner
open VertexQuestion

/-- Apply to the maximum of the finite set of vertex denominators. -/
theorem bound (q M : ℕ) (hq : 9 ≤ q) (upper : ∀ d, Realized q d → d ≤ M) :
    Nat.fib q < M := by
  obtain ⟨d,h,r⟩ := answer q hq
  exact lt_of_lt_of_le h (upper d r)

theorem stronger (q M : ℕ) (hq : 15 ≤ q) (upper : ∀ d, Realized q d → d ≤ M) :
    11 * Nat.fib q < 10 * M := by
  obtain ⟨d,r,h⟩ := tenPercent q hq
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left 10 (upper d r))

/-- The lcm over all vertices is one such D. -/
theorem sevenSizes (q D : ℕ)
    (hq : q = 12 ∨ q = 16 ∨ q = 17 ∨ q = 20 ∨ q = 24 ∨ q = 26 ∨ q = 31)
    (common : ∀ d, Realized q d → d ∣ D) :
    D ≠ (Finset.Icc 1 (Nat.fib q)).lcm id := by
  have bad : Obstruction q := by
    rcases hq with h|h|h|h|h|h|h <;> subst q
    · exact at12
    · exact at16
    · exact at17
    · exact at20
    · exact at24
    · exact at26
    · exact at31
  obtain ⟨d,r,no⟩ := bad
  intro eq
  exact no (eq ▸ common d r : d ∣ (Finset.Icc 1 (Nat.fib q)).lcm id)

-- Negative control. Without leastness a multiple 35>F9 passes at the all-zero corner.
theorem multipleTrap :
    ∃ x y : Fin 9 → ℝ, Vertex x y ∧ Nat.fib 9 < 35 ∧ Clears x y 35 ∧
       ¬ (∀ e : ℕ, 0 < e → Clears x y e → 35 ≤ e) := by
  let z : Fin 9 → ℝ := fun _ => 0
  have every (e : ℕ) : Clears z z e := fun _ =>
    ⟨⟨0, by simp [z]⟩,⟨0,by simp [z]⟩⟩
  refine ⟨z,z,⟨by simp [z],?_⟩,by decide,every 35,?_⟩
  · intro u v _ _ _ _ l _ b _
    exact ⟨funext (fun i => l i rfl), funext (fun i => b i rfl)⟩
  · exact fun h => (by decide : ¬ 35 ≤ 1) (h 1 (by decide) (every 1))

end Corner

#check @Corner.bound
#check @Corner.stronger
#check @Corner.sevenSizes
#print axioms Corner.bound
#print axioms Corner.stronger
#print axioms Corner.sevenSizes
#print axioms Corner.multipleTrap

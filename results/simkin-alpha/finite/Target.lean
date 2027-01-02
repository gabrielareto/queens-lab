import Board

/- An ordinary solution has one queen per row, specified by a permutation.
No symmetry quotient and no wraparound in the exclusion. -/
noncomputable section
namespace Rate129
open Real Filter
open scoped Topology
def count (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) //
    ∀ i j, i ≠ j → |((p i : ℕ) : ℤ) - (p j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}
def rate (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) ^ ((1 : ℝ) / n) / n) atTop (𝓝 (exp (-c)))
def mantissa : ℕ :=
  194400102260000149077907968640643615844077869593230107492567634699201175166418460701286627306834922594922011724503140696455606094
def digits (c : ℝ) : Prop :=
  ⌊c * 10^128⌋ = (mantissa : ℤ) ∧ ⌊c * 10^128 + 1/2⌋ = (mantissa : ℤ) + 1
def Goal : Prop := (∃! c, rate c) ∧ ∀ c, rate c → digits c
end Rate129

namespace AlphaBoard
open Real QD.Queens QD.Queens.StartFit
def side : ℕ := 2^1024

/-- All indices and constants in this condition are fixed. -/
def FiniteTest : Prop :=
  ∃ z : Label side → ℝ, Tests z ∧
    (1000*(Rate129.mantissa : ℝ)+640)/10^131 ≤ Border.Approx.A z ∧
    Border.Approx.A z ≤ (1000*(Rate129.mantissa : ℝ)+644)/10^131

def Reduction : Prop := FiniteTest → Rate129.Goal
end AlphaBoard

import Answer
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

namespace Corner
open VertexQuestion

/-- Least common multiple of the positive integers through n. -/
def upTo (n : ℕ) := (Finset.Icc 1 n).lcm id

theorem missing {n p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : n < p^k) : ¬ p^k ∣ upTo n := by
  have nz : ∀ a ∈ Finset.Icc 1 n, id a ≠ (0 : ℕ) := by
    intro a ha
    exact Nat.ne_of_gt (Finset.mem_Icc.mp ha).1
  have nu : upTo n ≠ 0 := by
    simp [upTo]
  intro hd
  have z := (hp.pow_dvd_iff_le_factorization nu).mp hd
  rw [upTo, Finset.factorization_lcm nz] at z
  have upper : (Finset.Icc 1 n).sup (fun a => (id a).factorization p) ≤ k-1 := by
    apply Finset.sup_le
    intro a ha
    have H : ¬ k ≤ (id a).factorization p := by
      intro le
      have hd' := (hp.pow_dvd_iff_le_factorization (nz a ha)).mpr le
      have hl := Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 hd'
      exact (not_le_of_gt h) (le_trans hl (Finset.mem_Icc.mp ha).2)
    omega
  exact (not_le_of_gt (Nat.sub_lt hk (by decide : 0 < 1))) (le_trans z upper)

/-- This contradicts the necessary common-multiple part of CHZ 6.5. -/
def Obstruction (q : ℕ) := ∃ d : ℕ, Realized q d ∧ ¬ d ∣ upTo (Nat.fib q)

theorem fromA (q p k : ℕ) (hq : 9 ≤ q) (hp : Nat.Prime p) (hk : 0 < k)
    (e : A q = p^k) : Obstruction q := by
  obtain ⟨r,h⟩ := familyA q hq
  rw [e] at r h
  exact ⟨_,r,missing hp hk h⟩

theorem fromB (q p k : ℕ) (hq : 11 ≤ q) (hp : Nat.Prime p) (hk : 0 < k)
    (e : B q = p^k) : Obstruction q := by
  obtain ⟨r,h⟩ := familyB q hq
  rw [e] at r h
  exact ⟨_,r,missing hp hk (lt_trans (familyA q (by omega)).2 h)⟩

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem at12 : Obstruction 12 :=
  fromA 12 149 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at16 : Obstruction 16 :=
  fromA 16 2 10 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at17 : Obstruction 17 :=
  fromA 17 1657 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at20 : Obstruction 20 :=
  fromA 20 7019 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at24 : Obstruction 24 :=
  fromA 24 48109 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at26 : Obstruction 26 :=
  fromB 26 133813 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

theorem at31 : Obstruction 31 :=
  fromB 31 1484009 1 (by decide) (by norm_num) (by decide) (by decide +kernel)

end Corner

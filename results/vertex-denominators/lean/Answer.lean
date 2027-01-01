import FirstSteps

namespace Corner
open VertexQuestion

def seq (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => seq a b n + seq a b (n+1)

theorem propagate {q a b : ℕ} (p : Ready (q+1) b a)
    (ha : 0 < a) (hb : a ≤ b) (n : ℕ) :
    Ready (q+n+1) (seq a b (n+1)) (seq a b n) ∧
    0 < seq a b n ∧ seq a b n ≤ seq a b (n+1) := by
  induction n with
  | zero => exact ⟨p,ha,hb⟩
  | succ n ih =>
    obtain ⟨r,h,k⟩ := ih
    refine ⟨?_,lt_of_lt_of_le h k,?_⟩
    · rw [seq, Nat.add_comm (seq a b n)]
      exact r.step
    · rw [seq]; omega

theorem allSizes {q a b : ℕ} (base : Realized q a) (p : Ready (q+1) b a)
    (ha : 0 < a) (hb : a ≤ b) (n : ℕ) : Realized (q+n) (seq a b n) := by
  cases n with
  | zero => exact base
  | succ n =>
    obtain ⟨r,h,k⟩ := propagate p ha hb n
    exact r.realized (lt_of_lt_of_le h k) k

theorem dominates (a b : ℕ) (g : ℕ → ℕ) (e : ∀ n, g (n+2) = g n + g (n+1))
    (h : g 0 < a) (k : g 1 < b) (n : ℕ) : g n < seq a b n := by
  suffices g n < seq a b n ∧ g (n+1) < seq a b (n+1) from this.1
  induction n with
  | zero => exact ⟨h,k⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [e n, seq]
    exact Nat.add_lt_add ih.1 ih.2

def A (q : ℕ) := seq 37 56 (q-9)
def B (q : ℕ) := seq 109 152 (q-11)

theorem familyA (q : ℕ) (hq : 9 ≤ q) :
    Realized q (A q) ∧ Nat.fib q < A q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold A
  rw [Nat.add_sub_cancel_left]
  refine ⟨allSizes nine firstA (by decide) (by decide) n, ?_⟩
  exact dominates 37 56 (fun m => Nat.fib (9+m))
    (fun _ => Nat.fib_add_two) (by decide) (by decide) n

theorem familyB (q : ℕ) (hq : 11 ≤ q) :
    Realized q (B q) ∧ A q < B q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold A B
  rw [Nat.add_sub_cancel_left, show 11+n-9 = n+2 by omega]
  refine ⟨allSizes eleven firstB (by decide) (by decide) n, ?_⟩
  apply dominates 109 152 (fun m => seq 37 56 (m+2)) _ (by decide) (by decide) n
  intro m
  rw [seq]

/-- A witness in the original closed real cube at every requested size. -/
theorem answer : ∀ q : ℕ, 9 ≤ q → FirstQuestion q := by
  intro q hq
  exact ⟨A q, (familyA q hq).2, (familyA q hq).1⟩

theorem Bstep (q : ℕ) (hq : 11 ≤ q) : B (q+2) = B q + B (q+1) := by
  unfold B
  rw [show q+2-11 = (q-11)+2 by omega, show q+1-11 = (q-11)+1 by omega, seq]

/-- A fixed relative improvement without estimating a limit. -/
theorem tenPercent (q : ℕ) (hq : 15 ≤ q) :
    ∃ d : ℕ, Realized q d ∧ 11 * Nat.fib q < 10 * d := by
  refine ⟨B q, (familyB q (by omega)).1,?_⟩
  suffices 11 * Nat.fib q < 10 * B q ∧
      11 * Nat.fib (q+1) < 10 * B (q+1) from this.1
  induction q, hq using Nat.le_induction with
  | base => decide +kernel
  | succ q h ih =>
    refine ⟨ih.2,?_⟩
    rw [Nat.fib_add_two, Bstep q (by omega)]
    omega

end Corner

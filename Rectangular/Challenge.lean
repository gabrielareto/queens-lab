module
public import Std
@[expose] public section

/-! Independent statement of the targets.
    Use bounded coordinates and equal absolute distances in the two axes. -/
namespace BoardCheck
set_option autoImplicit false

abbrev Cell (m n : Nat) := Fin m × Fin n

def distance (x y : Nat) := (x-y)+(y-x)

def sees {m n : Nat} (a b : Cell m n) : Prop :=
  a.1.val = b.1.val ∨ a.2.val = b.2.val ∨
    distance a.1.val b.1.val = distance a.2.val b.2.val

def valid (m n k : Nat) : Prop :=
  ∃ q : Fin k → Cell m n,
    (∀ i j, q i = q j → i = j) ∧
    (∀ i j, i ≠ j → ¬sees (q i) (q j)) ∧
    ∀ x : Cell m n, ∃ i, sees (q i) x

def dominates (m n k : Nat) : Prop :=
  ∃ q : Fin k → Cell m n,
    (∀ i j, q i = q j → i = j) ∧ ∀ x : Cell m n, ∃ i, sees (q i) x

theorem eight : valid 10 20 8 ∧ 8 < min (10-1) (20/2-1) := by sorry

theorem family (t : Nat) (hg : Nat.gcd t 6 = 1) : valid (15*t) (30*t) (14*t) := by sorry

theorem shift_and_trim (t h m n : Nat) (hg : Nat.gcd t 6 = 1) (hh : 4*h ≤ t)
    (hm : 14*t ≤ m) (hm' : m ≤ 15*t+h)
    (hn : 23*t+h ≤ n) (hn' : n ≤ 30*t+2*h) : valid m n (14*t) := by sorry

theorem gap (d : Nat) : ∃ m k, 0 < m ∧ valid m (2*m) k ∧ k+d ≤ m-1 := by sorry

theorem all_m (m : Nat) : ∃ k, valid m (2*m) k ∧ 61*k ≤ 56*m+3402 := by sorry

theorem all_large (m : Nat) (hm : 693 ≤ m) : ∃ k, valid m (2*m) k ∧ k < m-1 := by sorry

theorem finite_iteration (m d : Nat) :
    ∃ k, valid m (2*m) k ∧ 12*k ≤ 11*m + 672*23^d + 3*(m / 23^d) := by sorry

theorem asymptotic_bound (m z : Nat) (hz : 0 < z) (hm : m ≤ z*z) :
    ∃ k, valid m (2*m) k ∧ 12*k ≤ 11*m + 741*z := by sorry

theorem aspect_ratios (m n z : Nat) (hz : 0 < z) (hl : max m ((n+1)/2) ≤ z*z)
    (hm : 11*max m ((n+1)/2) + 741*z < 12*min (m-1) (n/2-1)) :
    ∃ k, valid m n k ∧ 12*k ≤ 11*max m ((n+1)/2) + 741*z ∧
      k < min (m-1) (n/2-1) := by sorry

theorem uniform_gap (R : Nat) (hr : 0 < R) :
    ∃ M : Nat, ∀ m n : Nat, M ≤ m →
      11*(R*m) + m ≤ 6*(R*n) → 11*(R*n) + 2*m ≤ 24*(R*m) →
      ∃ k, valid m n k ∧ k < min (m-1) (n/2-1) ∧
        24*(R*k) + m ≤ 24*(R*min (m-1) (n/2-1)) := by sorry

theorem forget_independence {m n k : Nat} (h : valid m n k) : dominates m n k := by sorry

theorem proposed_bound_false :
    ¬ (∀ m n k : Nat, 1 ≤ m → m ≤ n → 2 ≤ n → dominates m n k →
       min (m-1) (n/2-1) ≤ k) := by sorry

theorem both (m z : Nat) (hz : 0 < z) (hs : m ≤ z*z) :
    ∃ k, valid m (2*m) k ∧ dominates m (2*m) k ∧
       61*k ≤ 56*m+3402 ∧ 12*k ≤ 11*m+741*z ∧ (693 ≤ m → k < m-1) := by sorry

theorem seventy : valid 75 150 70 ∧ min (75-1) (150/2-1) = 74 := by sorry

end BoardCheck

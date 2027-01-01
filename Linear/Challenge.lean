module

public import Std

@[expose] public section

/-! Public specification. No import from the solution. A score of v means
there is a list of v distinct cells containing exactly the covered cells.
A configuration is an injection from Fin q. Any two labellings of its range
have the same validity, covered cells and independence. -/
namespace Statement
abbrev Point := Int × Int
abbrev Placement (q : Nat) := Fin q → Point

def onBoard (n : Nat) (p : Point) : Prop :=
  (n : Int)/2 + 1 - n ≤ p.1 ∧ p.1 ≤ (n : Int)/2 ∧
  (n : Int)/2 + 1 - n ≤ p.2 ∧ p.2 ≤ (n : Int)/2

def aligned (p z : Point) : Prop :=
  p.1 = z.1 ∨ p.2 = z.2 ∨ p.1 - p.2 = z.1 - z.2 ∨ p.1 + p.2 = z.1 + z.2

variable {q : Nat}
def valid (n : Nat) (P : Placement q) : Prop :=
  (∀ i, onBoard n (P i)) ∧ ∀ i j, P i = P j → i = j

def independent (P : Placement q) : Prop :=
  ∀ i j, i ≠ j → ¬ aligned (P i) (P j)

def covers (n : Nat) (P : Placement q) (v : Nat) : Prop :=
  ∃ L : List Point, L.Nodup ∧ L.length = v ∧
    ∀ z, z ∈ L ↔ onBoard n z ∧ ∃ i, aligned (P i) z

def top (q n v : Nat) : Prop :=
  (∃ P : Placement q, valid n P ∧ covers n P v) ∧
  ∀ (P : Placement q) k, valid n P → covers n P k → k ≤ v

def close (n v t : Nat) (P : Placement q) : Prop :=
  valid n P ∧ ∃ k, covers n P k ∧ v ≤ k+t

def first (q t b : Nat) : Prop :=
  (0 < b ∧ ∃ P : Placement q, valid b P) ∧
  ∀ (n v : Nat) (P : Placement q), b ≤ n → top q n v → close n v t P → independent P

def second (q t b : Nat) : Prop :=
  (0 < b ∧ ∃ P : Placement q, valid b P) ∧
  ∀ (n v w : Nat) (P : Placement q), b ≤ n → top q n v → top q (n+2) w →
    (close n v t P ↔ close (n+2) w t P)

def least (P : Nat → Prop) (b : Nat) := P b ∧ ∀ c, P c → b ≤ c

def level (n v j : Nat) (P : Placement q) : Prop :=
  valid n P ∧ ∃ k, covers n P k ∧ k+j = v

def column (q n v : Nat) : Prop :=
  (∃ P : Placement q, valid n P ∧ independent P ∧ covers n P v) ∧
  ∀ (P : Placement q) k, valid n P → independent P → covers n P k → k ≤ v

def Bounds : Prop := ∀ q t : Nat, 2 ≤ q →
  ∃ a b, least (first q t) a ∧ least (second q t) b ∧
    q + t/3 + 1 ≤ a ∧ a ≤ 14*(q-1)+3+t ∧ a ≤ b ∧ b ≤ 33*(q-1)+7+3*t

def Deficits : Prop := ∀ q t n : Nat, 2 ≤ q → 33*(q-1)+7+3*t ≤ n →
  ∃ v, top q n v ∧ top q (n+2) (v+8*q) ∧
    ∀ j, j ≤ t → ∀ P : Placement q, level n v j P ↔ level (n+2) (v+8*q) j P

def Columns : Prop := ∀ q n : Nat, 2 ≤ q → 33*q ≤ n+26 →
  ∃ v, column q n v ∧ column q (n+2) (v+8*q)
end Statement


-- Comparator specification only. No imports from the solution.
namespace Verified
theorem bounds : Statement.Bounds := by sorry
theorem deficits : Statement.Deficits := by sorry
theorem columns : Statement.Columns := by sorry
end Verified

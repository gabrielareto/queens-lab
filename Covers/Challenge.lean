module

public import Std

@[expose] public section

namespace Queens.Frame

abbrev Cell := Int × Int

/-- The left endpoint is -⌊(n-1)/2⌋ when n is positive. For n = 0
the interval is empty. -/
def lo (n : Nat) : Int := (n : Int) / 2 + 1 - n
def hi (n : Nat) : Int := (n : Int) / 2

def Square (a b : Int) (z : Cell) : Prop :=
  a ≤ z.1 ∧ z.1 ≤ b ∧ a ≤ z.2 ∧ z.2 ≤ b

def Board (n : Nat) (z : Cell) : Prop := Square (lo n) (hi n) z
/-- Sharing a queen line includes the case of the occupied cell. -/
def Hits (p z : Cell) : Prop :=
  p.1 = z.1 ∨ p.2 = z.2 ∨ p.1 - p.2 = z.1 - z.2 ∨ p.1 + p.2 = z.1 + z.2

def Independent {q : Nat} (C : Fin q → Cell) : Prop :=
  ∀ i j, i ≠ j → ¬ Hits (C i) (C j)

def Covered {q : Nat} (n : Nat) (C : Fin q → Cell) (z : Cell) : Prop :=
  Board n z ∧ ∃ i, Hits (C i) z
end Queens.Frame

namespace Queens.Score
open Queens.Frame

def distinct : List Cell → List Cell
  | [] => []
  | a :: xs => let ys := distinct xs; if a ∈ ys then ys else a :: ys
def axis (n : Nat) := (List.range n).map fun (i : Nat) => lo n + (i : Int)
def cells (n : Nat) : List Cell :=
  distinct ((axis n).flatMap fun x => (axis n).map fun y => (x,y))
variable {q n v t j : Nat} {C : Fin q → Cell}
open scoped Classical

noncomputable def marks (n : Nat) (C : Fin q → Cell) : List Cell :=
  (cells n).filter fun z => decide (Covered n C z)
noncomputable def score (n : Nat) (C : Fin q → Cell) := (marks n C).length

def Valid (n : Nat) (C : Fin q → Cell) : Prop :=
  (∀ i, Board n (C i)) ∧ ∀ i j, C i = C j → i = j

def Maximum (q n v : Nat) : Prop :=
  (∃ C : Fin q → Cell, Valid n C ∧ score n C = v) ∧
  ∀ C : Fin q → Cell, Valid n C → score n C ≤ v

def Level (n v j : Nat) (C : Fin q → Cell) : Prop :=
  Valid n C ∧ score n C + j = v

def Near (n v t : Nat) (C : Fin q → Cell) : Prop :=
  Valid n C ∧ v ≤ score n C + t
end Queens.Score

namespace Queens.SixBands
open Queens.Frame Queens.Score
variable {q n : Nat}

def Upper (j n a : Nat) : Prop :=
  ∀ C : Fin j → Cell, Valid n C → Independent C → score n C ≤ a

def B : Nat → Nat → Nat
  | 1, n => 4*n - 3
  | 2, n => 8*n - 20
  | 3, n => 12*n - 43 - n%2
  | 4, n => 16*n - 72
  | 5, n => 20*n + n%2 - 108
  | 6, n => 24*n - 158
  | _, _ => 0

def Bases : Prop :=
  ∀ j n, 2 ≤ j → j ≤ 4 → 15 ≤ n → n ≤ 16 → Upper j n (B j n)

def Box (X : Fin q → Cell) := ∀ i, Square (-5) 5 (X i)

def Anchor (j n : Nat) : Prop :=
  Maximum j n (B j n) ∧
  ∀ C : Fin j → Cell, Near n (B j n) 2 C → Independent C ∧ Box C

def Anchors : Prop := ∀ j n, (j = 5 ∨ j = 6) → (n = 48 ∨ n = 49) → Anchor j n

theorem sharp_tail (base : Bases) (inputs : Anchors) (hq : q = 5 ∨ q = 6) (hn : 48 ≤ n) :
    Anchor q n ∧ (∀ j, j ≤ 2 → ∀ X : Fin q → Cell,
      Level n (B q n) j X ↔ Level (n+2) (B q (n+2)) j X) := by sorry

end Queens.SixBands

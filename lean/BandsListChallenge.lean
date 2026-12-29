import Queens.Score

-- Comparison only. These three holes state the questions. This file is not imported by the solution.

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

namespace Queens.MaskLists
variable {A Z : Type}

def total (f : A → Rat) : List A → Rat
  | [] => 0
  | x :: xs => f x + total f xs

def kept (p : Z → Rat) (L : Z → Bool) (zs : List Z) : Rat :=
  total p (zs.filter L)

def success (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (L : A → Z → Bool) : Rat :=
  total (fun a => w a * kept (p a) (L a) zs) axes

theorem list_bound (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (L E : A → Z → Bool) (m : Nat) (u : Rat)
    (hw : ∀ a, 0 ≤ w a) (norm : total w axes = 1)
    (hp : ∀ a z, 0 ≤ p a z) (hu : 0 ≤ u)
    (small : ∀ a, (zs.filter (L a)).length ≤ m)
    (atom : ∀ a z, E a z = false → p a z ≤ u) :
    success axes zs w p L ≤ success axes zs w p E + ↑m * u := by sorry

theorem short_list (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (u : Rat) (hp : ∀ a z, 0 ≤ p a z)
    (norm : ∀ a, total (p a) zs = 1) :
    ∃ L : A → Z → Bool, (∀ a, ↑(zs.filter (L a)).length * u ≤ (1 : Rat)) ∧
      success axes zs w p (fun a z => !(L a z)) =
      success axes zs w p (fun a z => decide (p a z < u)) := by sorry

end Queens.MaskLists

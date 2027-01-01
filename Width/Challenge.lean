module

public import Std

@[expose] public section

/- Frozen comparison questions only. Intentional holes are excluded from proof imports.
   Adapted from Width11.lean at da8f7d2c, CC BY 4.0 by ChatGPT via Codex.
   These regression targets share provenance with the proofs. -/

/-!
A finite counterexample to D. Mikhailovskii, arXiv:1805.07329v1, Conjecture 3.4.
Coordinates are stored in Fin n (zero-based). The affine equation restores the
one-based arguments and values of Definition 1.3. Finite decision checks use kernel-verified reduction.
-/

namespace Width11

abbrev Board (n : Nat) := Fin n → Fin n

/-- Injective rows, distinct sums and distinct differences, on an ordinary board.
An injection from Fin n to itself is a permutation. -/
abbrev Legal {n : Nat} (f : Board n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    f i ≠ f j ∧ i.val + (f i).val ≠ j.val + (f j).val ∧
    i.val + (f j).val ≠ j.val + (f i).val

/-- Definition 2.2 in zero-based coordinates, allowing different outer boards.
Taking all A j equal recovers ordinary composition (Definition 2.1). -/
def Composite (n : Nat) (generalized : Bool) : Prop :=
  ∃ (m k : Nat), 1 < m ∧ 1 < k ∧ m*k = n ∧
    ∃ (A : Fin k → Board m) (B : Board k) (C : Board n),
      (∀ j, Legal (A j)) ∧ Legal B ∧ Legal C ∧
      (generalized = true ∨ ∀ j l : Fin k, A j = A l) ∧
      ∀ (i : Fin m) (j : Fin k), ∃ x : Fin n,
        x.val = k*i.val + j.val ∧ (C x).val = k*((A j) i).val + (B j).val

def QIrreducible (n : Nat) := ¬ Composite n false

/-- Index classes 0,1 correspond respectively to odd and even paper indices. -/
def cls {n : Nat} (i : Fin n) : Fin 2 := Fin.ofNat 2 i.val

/-- The nonempty fibers of a nondecreasing label map are
consecutive intervals. Skipping labels permits fewer than r pieces. Coefficients
are indexed by both the piece and the parity class. -/
def Fits {n r : Nat} (f : Board n) (s : Fin n → Fin r)
    (a : Fin r → Fin 2 → Fin n) (b : Fin r → Fin 2 → Fin (n+1)) : Prop :=
  (∀ i j, i ≤ j → s i ≤ s j) ∧
  ∀ i, (f i).val + 1 =
    ((a (s i) (cls i)).val.succ * (i.val+1) + (b (s i) (cls i)).val) % (n+1)

def WidthLE {n : Nat} (f : Board n) (r : Nat) : Prop :=
  ∃ s a b, Fits (r := r) f s a b

def mirror {n : Nat} (x : Bool) (i : Fin n) : Fin n :=
  if x then ⟨n - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt i.pos Nat.zero_lt_one)⟩ else i

/-- Coordinate interchange followed by independent coordinate reflections.
This is the graph image from h to f, in the generation direction of Def. 3.3. -/
def Generates {n : Nat} (h f : Board n) : Prop :=
  ∃ t x y : Bool, ∀ i,
    if t then f (mirror x (h i)) = mirror y i
    else f (mirror x i) = mirror y (h i)

def Fundamental {n : Nat} (S : Board n → Prop) : Prop :=
  (∀ h, S h → Legal h) ∧ (∀ f, Legal f → ∃ h, S h ∧ Generates h f)

def Conjecture34 : Prop :=
  ∀ n : Nat, n > 3 → QIrreducible (n-1) → QIrreducible n →
    ∃ S : Board n → Prop, Fundamental S ∧ ∀ h, S h → WidthLE h 4

def f : Board 11 := fun i => [4,2,7,5,10,1,9,6,8,3,0].get i
def g : Board 11 := fun i => [10,5,1,9,0,3,7,2,8,6,4].get i

def orient (t x y : Bool) : Board 11 := fun i =>
  if t then mirror x (g (mirror y i)) else mirror y (f (mirror x i))

theorem exact_width : ∀ t x y : Bool,
    Legal (orient t x y) ∧ Generates (orient t x y) f ∧
    WidthLE (orient t x y) 5 ∧ (∀ r, WidthLE (orient t x y) r → 5 ≤ r) := by sorry
theorem counterexample :
    QIrreducible 10 ∧ QIrreducible 11 ∧ Legal f ∧
    ∀ h, Generates h f → ¬ WidthLE h 4 := by sorry
theorem refutation : ¬ Conjecture34 := by sorry

end Width11

namespace WidthMinimum
open Width11
def good (n : Nat) := ∃ S : Board n → Prop, Fundamental S ∧ ∀ h, S h → WidthLE h 4
def fails (n : Nat) := 3 < n ∧ QIrreducible (n-1) ∧ QIrreducible n ∧ ¬ good n

theorem smaller (n : Nat) (hn : 3 < n) (le : n < 11) : good n := by sorry
theorem leastFailure : fails 11 ∧ ∀ n : Nat, fails n → 11 ≤ n := by sorry
end WidthMinimum

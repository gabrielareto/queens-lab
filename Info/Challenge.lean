module

public import Std

@[expose] public section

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

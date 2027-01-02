import IntData

namespace PieceCert

/-- Fixed point evaluation of the tail beginning at the power i+1,
with the first i powers of the argument factored out. -/
def hornerLog (p d : Int) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => p * (S / ((i:Int)+1) + hornerLog p d (i+1) n) / d

def logZ (a d : Int) : Int := -hornerLog (d-a) d 0 320

def twoZ : Int := logZ 4 3 - logZ 2 3

def shiftA (a k : Int) : Int := a * 2^(k+3).toNat

def anchorZ (a k : Int) : Int := logZ (shiftA a k) (8*D) - k*twoZ

def anchorOK (a g : Int) (k : Int) : Prop :=
  0 < a ∧ -3 ≤ k ∧ k ≤ 2 ∧
  2*(8*D) ≤ 3*shiftA a k ∧ 3*shiftA a k ≤ 4*(8*D) ∧
  (anchorZ a k - g).natAbs * 10^144 ≤ S.toNat

instance (a g k : Int) : Decidable (anchorOK a g k) := by
  unfold anchorOK
  infer_instance

end PieceCert

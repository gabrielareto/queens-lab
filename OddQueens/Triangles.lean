module

public import Init

@[expose] public section

/- An integer quadrant count under a strict sum and a strict difference cut.
For a layer x+y=s, choose y and set x=s-y. The admissible y form an
initial interval of length width s d. No assumption on the sign of d. -/
namespace Slice

def width (s : Nat) (d : Int) : Nat := min (s+1) (((s:Int)+d+1).toNat / 2)
def count (d : Int) : Nat → Nat
  | 0 => 0
  | s+1 => count d s + width s d

theorem member (s y : Nat) (d : Int) :
    y < width s d ↔ y ≤ s ∧ (y:Int)-((s:Int)-y) < d := by
  unfold width
  omega

def tri : Nat → Nat
  | 0 => 0
  | s+1 => tri s + (s+1)

def stripe : Nat → Nat
  | 0 => 0
  | s+1 => stripe s + (s+2)/2

theorem triangular (m : Nat) : 2*tri m = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tri,Nat.mul_add,ih,Nat.add_mul, Nat.one_mul,Nat.mul_add m (m+1) 1,Nat.mul_one]
    omega

theorem correction (m : Nat) :
    4*stripe m + (m+1)%2 = (m+1)*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stripe, Nat.mul_add, Nat.add_mul (m+1) 1, Nat.one_mul,
        Nat.mul_add (m+1) (m+1) 1, Nat.mul_one]
    omega

theorem positive (m : Nat) (d : Int) (hd : 0 ≤ d) :
    count d m + stripe ((m:Int)-d).toNat = tri m := by
  induction m with
  | zero =>
    rw [show ((0:Nat):Int)-d = -d by omega, show (-d).toNat = 0 by omega]
    rfl
  | succ m ih =>
    rw [count,tri]
    unfold width
    by_cases h : d ≤ (m:Int)
    · rw [show (((m+1:Nat):Int)-d).toNat = ((m:Int)-d).toNat+1 by omega, stripe]
      omega
    · rw [show (((m+1:Nat):Int)-d).toNat = 0 by omega, stripe]
      rw [show ((m:Int)-d).toNat = 0 by omega, stripe] at ih
      omega

theorem negative (m : Nat) (d : Int) (hd : d < 0) :
    count d m = stripe ((m:Int)+d-1).toNat := by
  induction m with
  | zero =>
    rw [show (((0:Nat):Int)+d-1).toNat = 0 by omega]
    rfl
  | succ m ih =>
    rw [count,ih]
    unfold width
    by_cases h : 1 ≤ (m:Int)+d
    · rw [show (((m+1:Nat):Int)+d-1).toNat = ((m:Int)+d-1).toNat+1 by omega, stripe]
      omega
    · rw [show (((m+1:Nat):Int)+d-1).toNat = 0 by omega,
        show ((m:Int)+d-1).toNat = 0 by omega, stripe]
      omega
end Slice

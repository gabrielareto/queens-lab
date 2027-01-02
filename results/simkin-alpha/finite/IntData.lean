import Init

/-! Integer part of the logarithm certificate. -/
namespace PieceCert
def D : Int := 2^320
def S : Int := 2^528
def B : Int := 2^1024
def unit : Int := 10^144

def evalZ (p : List Int) (x : Int) : Int :=
  p.foldr (fun a z => a + x*z) 0

def sizeZ (p : List Int) : Nat := p.foldr (fun a z => a.natAbs + z) 0

def grad (k : Nat) : List Int → List Int
  | [] => []
  | a :: xs => (k:Int)*a :: grad (k+1) xs

def diffZ (p : List Int) := grad 1 p.tail

def plusZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plusZ p q

def timesZ (k : Int) (p : List Int) := p.map (fun a => k*a)

def integrate (i : Nat) : List Int → Int
  | [] => 0
  | a :: p => a / ((i:Int)+1) + integrate (i+1) p

def intOK (c : List Int) (target : Int) : Prop :=
  c.length ≤ 427 ∧ (sizeZ c:Int) ≤ 10^10*S ∧
  (integrate 0 c * unit - target*S).natAbs * 10^138 ≤ (unit*S).toNat

instance (c : List Int) (v : Int) : Decidable (intOK c v) := by
  unfold intOK
  infer_instance
end PieceCert

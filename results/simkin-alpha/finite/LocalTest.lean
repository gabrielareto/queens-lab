import AnchorData

namespace PieceCert
def weight2 (p : List Int) : Nat := p.foldr (fun a z => a.natAbs + 2*z) 0

def sourceOK (a p : List Int) (rev : Bool) : Prop :=
  if rev then evalZ p B = evalZ a (1-B) ∧ (sizeZ p:Int) + weight2 a < B
  else a = p

instance (a p : List Int) (rev : Bool) : Decidable (sourceOK a p rev) := by
  unfold sourceOK
  infer_instance

def makeG (p c : List Int) (d : Int) := plusZ c (timesZ (d * 2^208) p)

def derivOK (p g r : List Int) : Prop :=
  evalZ p B * evalZ (diffZ g) B - S * evalZ (diffZ p) B = evalZ r B ∧
  (sizeZ p:Int)*sizeZ (diffZ g) + S * sizeZ (diffZ p) + sizeZ r < B ∧
  (sizeZ r:Int)*10^144 ≤ S*D

instance (p g r : List Int) : Decidable (derivOK p g r) := by
  unfold derivOK; infer_instance

def ok (a : List Int) (v d : Int) (rev : Bool) (p c r : List Int) (k : Int) : Prop :=
  sourceOK a p rev ∧
  (sizeZ p:Int) ≤ 6*D ∧
  D ≤ 6*(p.headD 0-(sizeZ p.tail:Int)) ∧
  intOK c v ∧
  derivOK p (makeG p c d) r ∧
  anchorOK (p.headD 0) ((makeG p c d).headD 0) k

instance (a : List Int) (v d : Int) (rev : Bool) (p c r : List Int) (k : Int) :
    Decidable (ok a v d rev p c r k) := by
  unfold ok; infer_instance

def decode (w : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | i+1, z => (((z % (2^w) : Nat) : Int) - 2^(w-1)) :: decode w i (z >>> w)

def Evidence (a : List Int) (v d : Int) (rev : Bool) : Prop :=
  ∃ (p c r : List Int) (k : Int), ok a v d rev p c r k
end PieceCert

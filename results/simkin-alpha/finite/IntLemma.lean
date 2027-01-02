import IntData
import Handoff129
namespace PieceCert
def ev {K : Type} [Ring K] (p : List ℤ) (x : K) : K :=
  p.foldr (fun a z => (a:K) + x*z) 0
def coeff (c : List ℤ) (i : ℕ) : ℚ := ((c[i]?.getD 0:ℤ):ℚ)/(S:ℚ)
end PieceCert

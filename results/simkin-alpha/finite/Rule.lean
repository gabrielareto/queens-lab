import RuleData
import Board
namespace GridRule
def average (r : Nodes) (f : ℚ → ℚ) : ℚ :=
  r.foldr (fun p t => ((p.2:ℚ)/L) * f ((p.1:ℚ)/L) + t) 0
end GridRule

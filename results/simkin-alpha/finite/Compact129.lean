import Pieces129
import Compression
import Lines

/-! Sufficient local tests using only the two checked quadrature rules
and direct evaluations on individual cells. No full line sums in the premises.
Quantification over sample locations still requires a uniform proof. -/
namespace AlphaBoard.Pieces
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

def RowTest (d : ℕ) (xs : List ℤ) : Prop :=
  ∀ j : Fin (2*128),
  SegmentMatch (1/2) (fun i => body trial (decom rowCount (j,i)))
    (fun _ => -1) d (paired 128 xs j)

def PlusTest (xs : List ℤ) : Prop :=
  ∀ j : Fin (2*256),
  SegmentMatch 1 (fun i => diagBody trial (decom diagCount (j,i)))
    (fun i => offset trial (decom diagCount (j,i))) 2 (paired 256 xs j)

structure Compact (d : Data) : Prop where
  rows : RowTest 1 d.r
  rows2 : RowTest 2 d.r2
  plus2 : PlusTest d.p2
  axis : Track axisCount (1/2) (axialLog trial) d.la
  slant : Track slantCount 1 (padded (n:=side) (diagLog trial)) d.lh

theorem materialize {d : Data} (h : Compact d) : Fits d := by
  refine ⟨?_,?_,?_,h.axis,h.slant⟩
  · intro j
    refine compressed (Or.inl rfl) ?_ (h.rows j)
    intro i
    rw [pow_one]
    exact row_formula trial _
  · intro j
    refine compressed (Or.inr rfl) ?_ (h.rows2 j)
    intro i
    exact congrArg (fun z : ℚ => z^2) (row_formula trial _)
  · intro j
    refine compressed (Or.inr rfl) ?_ (h.plus2 j)
    intro i
    exact diag_formula trial _

theorem of_compact (h : Compact saved) : Rate129.Goal :=
  conditional_goal (materialize h)

example : True := by
  fail_if_success
    have unconditional : Rate129.Goal := of_compact
  trivial

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.materialize
#print axioms AlphaBoard.Pieces.of_compact
#check @AlphaBoard.Pieces.of_compact

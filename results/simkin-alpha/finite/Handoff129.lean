import Compact129
import LogModel
import LogIndex

/-! Local data needed for an unconditional result using this route.
The tests involve the actual functions and tables. No local identities
or derivative inequalities are assumed as axioms. -/
namespace AlphaBoard.Pieces
open QD.Queens
set_option exponentiation.threshold 2048
set_option maxHeartbeats 800000

def physical {b : ℕ} (p : List (List ℤ)) (j : Fin (2*b)) (x : ℚ) : ℚ :=
  pieceVal p (which j) (if j.val < b then 1-x else x)

structure LogTests (d : Data) : Prop where
  ax : ∀ j : Fin (2*64), LogModel (physical axialData j) 0 (paired 64 d.la j)
  dg : ∀ j : Fin (2*128), LogModel (physical slantData j) 1 (paired 128 d.lh j)

structure CellTests (d : Data) : Prop where
  first : RowTest 1 d.r
  square : RowTest 2 d.r2
  diag : PlusTest d.p2

private theorem axis_bounded (i : Fin side) : |axialLog trial i| ≤ 12 :=
  (log_size _ (factors_pass (rowTag i))).trans (by norm_num)

private theorem slant_bounded (k : Fin (2*side)) :
    |padded (n:=side) (diagLog trial) k| ≤ 12 := by
  unfold padded
  split
  · rename_i h
    let l : Label side := .inr (.inr ⟨k.val,h⟩)
    have b := factors_pass l
    change |logSeries (trial l) - trial l| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (log_size _ b)
      ((abs_of_nonneg (le_trans (by norm_num) b.1)).le.trans b.2)).trans (by norm_num))
  · norm_num

theorem compact_of_tests {d : Data} (h : CellTests d) (l : LogTests d) : Compact d := by
  refine ⟨h.first,h.square,h.diag,?_,?_⟩
  · intro j
    refine log_match (by positivity) (by norm_num) (by norm_num) (l.ax j)
      (fun i => axis_bounded _) ?_
    intro i _
    rw [zero_mul,sub_zero]
    exact axis_index j i
  · intro j
    refine log_match (by positivity) (by norm_num) le_rfl (l.dg j)
      (fun i => slant_bounded _) ?_
    intro i hi
    rw [one_mul]
    exact slant_index j i hi

theorem to_check (h : CellTests saved) (l : LogTests saved) : Check :=
  of_local_bounds (materialize (compact_of_tests h l))

theorem conditional_129 (h : CellTests saved) (l : LogTests saved) : Rate129.Goal :=
  conditional_digits (to_check h l)

example : True := by
  fail_if_success
    have unconditional : Rate129.Goal := conditional_129
  trivial

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.compact_of_tests
#print axioms AlphaBoard.Pieces.to_check
#print axioms AlphaBoard.Pieces.conditional_129
#check @AlphaBoard.Pieces.conditional_129

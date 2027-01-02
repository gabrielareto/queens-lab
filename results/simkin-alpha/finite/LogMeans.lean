import LogDone

/-! The two rational logarithmic grid means, with no residual assumptions. -/
namespace AlphaBoard.Pieces
open QD.Queens
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

private theorem ax_limit (i : Fin side) : |axialLog trial i| ≤ 12 :=
  (log_size _ (factors_pass (rowTag i))).trans (by norm_num)

private theorem dg_limit (k : Fin (2*side)) :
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

theorem log_tracks :
    Track axisCount (1/2) (axialLog trial) saved.la ∧
    Track slantCount 1 (padded (n:=side) (diagLog trial)) saved.lh := by
  constructor
  · intro j
    refine log_match (by positivity) (by norm_num) (by norm_num) (log_tests.ax j)
      (fun i => ax_limit _) ?_
    intro i _
    rw [zero_mul,sub_zero]
    exact axis_index j i
  · intro j
    refine log_match (by positivity) (by norm_num) le_rfl (log_tests.dg j)
      (fun i => dg_limit _) ?_
    intro i hi
    rw [one_mul]
    exact slant_index j i hi

theorem log_means :
    |mean (axialLog trial) - center saved.la| ≤ 2/10^135 ∧
    |mean (padded (n:=side) (diagLog trial)) - center saved.lh| ≤ 2/10^135 := by
  obtain ⟨_,_,_,a,s,_⟩ := saved_ready
  have large : 2^1016 ≤ (2:ℕ)^1017 := by decide +kernel
  exact ⟨track_mean (by decide) large (by norm_num) (by norm_num) a log_tracks.1,
         track_mean (by decide) large (by norm_num) le_rfl s log_tracks.2⟩

/-- Adding the unknown true row mean back to the grid value isolates
the contribution of the two log families and the exact constant terms. -/
theorem value_plus_row :
    |(qvalue trial + mean (qrowErr trial)) - (price saved + center saved.r)| ≤
      12/10^135 := by
  have e : qvalue trial = 5 - mean (qrowErr trial) - 2/(side:ℚ) +
      2*mean (axialLog trial) + 4*mean (padded (n:=side) (diagLog trial)) :=
    price_fold side_pos axialData slantData
  rw [e]
  unfold price
  have a := abs_le.mp log_means.1
  have s := abs_le.mp log_means.2
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,s.1,s.2]

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.log_tracks
#print axioms AlphaBoard.Pieces.log_means
#print axioms AlphaBoard.Pieces.value_plus_row
#check @AlphaBoard.Pieces.log_means
#check @AlphaBoard.Pieces.value_plus_row

import Sampling

/-! Symmetry of the sampled factors and reduction of the rational tests.
The board remains ordinary and all diagonal labels still contribute. -/
namespace AlphaBoard
open Finset QD.Queens QD.Queens.StartFit
variable {n : ℕ} {a b : List (List ℤ)}

lemma folded_transpose (i j : Fin n) :
    qcell (sample (n:=n) a b) i j = qcell (sample (n:=n) a b) j i := by
  have hd : slantArg (n:=n) (diff (i,j)) = slantArg (n:=n) (diff (j,i)) := by
    have h : gapNat (diff (i,j)).val (n-1) = gapNat (diff (j,i)).val (n-1) := by
      simp only [diff,gapNat]
      omega
    simp only [slantArg,h]
  have hp : QD.Queens.plus (i,j) = QD.Queens.plus (j,i) := by
    ext; simp [QD.Queens.plus, add_comm]
  simp only [qcell, rowTag, colTag, sample, hd, hp]
  rw [mul_comm (stored a (axisArg i)) (stored a (axisArg j))]

private lemma swapLabels (i j : Fin n) :
    diff (i,j.rev) = QD.Queens.plus (i,j) ∧ QD.Queens.plus (i,j.rev) = diff (i,j) := by
  constructor <;> ext <;> simp only [diff, QD.Queens.plus, Fin.val_rev] <;> omega

lemma folded_reflect (i j : Fin n) :
    qcell (sample (n:=n) a b) i j.rev = qcell (sample (n:=n) a b) i j := by
  have hr : axisArg j.rev = axisArg j := by
    have h : gapNat (2*j.rev.val+1) n = gapNat (2*j.val+1) n := by
      simp only [Fin.val_rev,gapNat]
      omega
    simp only [axisArg,h]
  obtain ⟨hd,hp⟩ := swapLabels i j
  simp only [qcell,rowTag,colTag,sample,hr,hd,hp]
  rw [mul_right_comm]

lemma folded_column (j : Fin n) :
    qcolErr (sample (n:=n) a b) j = qrowErr (sample (n:=n) a b) j := by
  unfold qcolErr qrowErr
  congr 1
  exact sum_congr rfl fun i _ => folded_transpose i j

lemma folded_diagonal (k : Fin (2*n-1)) :
    qdiagErr (sample (n:=n) a b) (.inl k) =
    qdiagErr (sample (n:=n) a b) (.inr k) := by
  have hp : qproject (qcell (sample (n:=n) a b)) (.inl k) =
      qproject (qcell (sample (n:=n) a b)) (.inr k) := by
    unfold qproject
    apply sum_congr rfl
    intro i _
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro j
    simp only [Fin.revPerm_apply, folded_reflect]
    simp [labels, (swapLabels i j).2]
  unfold qdiagErr
  rw [hp]
  rfl

theorem fold_tests (h : Bands a b)
    (r2 : (∑ i, (qrowErr (sample (n:=n) a b) i)^2) ≤ (n:ℚ)/10^130)
    (d2 : (∑ k : Fin (2*n-1), (qdiagErr (sample (n:=n) a b) (.inr k))^2) ≤
      (n:ℚ)/(2*10^134))
    (r : ∀ i, |qrowErr (sample (n:=n) a b) i| ≤ 1/100000)
    (d : ∀ k : Fin (2*n-1), |qdiagErr (sample (n:=n) a b) (.inr k)| ≤ 1/100000) :
    QTests (sample (n:=n) a b) := by
  refine ⟨r2, ?_, ?_, r, ?_, ?_, lower_sample_cell h, ?_⟩
  · simpa only [folded_column] using r2
  · rw [Fintype.sum_sum_type]
    simp only [folded_diagonal]
    linarith only [d2]
  · intro j
    rw [folded_column]
    exact r j
  · rintro (k|k)
    · rw [folded_diagonal]
      exact d k
    · exact d k
  · intro l
    exact le_trans (by norm_num : (1731:ℚ)/10000 ≤ 1734/10000) (dg_bound (n:=n) h l).1

#print axioms folded_transpose
#print axioms folded_reflect
#print axioms folded_column
#print axioms folded_diagonal
#print axioms fold_tests

end AlphaBoard

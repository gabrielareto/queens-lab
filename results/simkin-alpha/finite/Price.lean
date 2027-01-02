module
public import SimkinBound

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Transfer of the fitted board to the R3 cost
and the two diagonal families. Column reflection adapts the method of
PartFitSymmetry in Base.lean. See SOURCES.md. -/
noncomputable section
namespace Border.Price
open Finset Real QD.Queens.StartFit QueensEntropy
open QD.Queens (Label labels diff rowTag colTag support)
variable {n : ℕ} {x : Label n → ℝ}

def q (x : Label n → ℝ) (e : Fin n × Fin n) : ℝ := prices x (labels e)
def h (x : Label n → ℝ) (k : D n) : ℝ := exp (Simkin.posDiag x k.val)

private def reflect (x : Label n → ℝ) : Label n → ℝ
  | .inl (.inl i) => x (rowTag i)
  | .inl (.inr j) => x (colTag j.rev)
  | .inr (.inl k) => x (.inr (.inr k))
  | .inr (.inr k) => x (.inr (.inl k))

private lemma reflectPrice (x : Label n → ℝ) (i j : Fin n) :
    prices (reflect x) (labels (i,j)) = prices x (labels (i,j.rev)) := by
  have hd : diff (i,j) = QD.Queens.plus (i,j.rev) := by
    ext; simp [diff,QD.Queens.plus,Fin.val_rev]; omega
  have hp : QD.Queens.plus (i,j) = diff (i,j.rev) := by
    ext; simp [diff,QD.Queens.plus,Fin.val_rev]; omega
  simp only [prices,along_xy,colTag,rowTag,reflect,hd,hp]
  rw [add_right_comm]

private lemma reflectObjective (x : Label n → ℝ) :
    objective (reflect x) = objective x := by
  have C : (∑ i, ∑ j, prices (reflect x) (labels (i,j))) =
      ∑ i, ∑ j, prices x (labels (i,j)) := by
    apply sum_congr rfl
    intro i _
    exact Fintype.sum_equiv Fin.revPerm _ _ fun j => reflectPrice x i j
  have L : (∑ i, reflect x i) = ∑ i, x i := by
    simp only [Label,Fintype.sum_sum_type,reflect,colTag,rowTag]
    rw [← Equiv.sum_comp Fin.revPerm (fun i => x (.inl (.inr i)))]
    simp only [Fin.revPerm_apply]
    ring
  have S : (∑ l : Diag n, exp (reflect x (.inr l))) =
      ∑ l : Diag n, exp (x (.inr l)) := by
    simp only [Diag,Fintype.sum_sum_type,reflect]
    rw [add_comm]
  rw [objective,objective,L,S,cells,cells,C]

private lemma invariant (hn : 1224 ≤ n) (hx : Fitted x) :
    x = reflect x := by
  apply normalized_unique (by omega) hx.balanced _ hx.equal
  · have col : colSum (reflect x) = colSum x :=
      Equiv.sum_comp Fin.revPerm (fun i => x (colTag i))
    rw [col]
    exact hx.equal
  · apply stationary
    intro z
    rw [reflectObjective]
    exact hx.optimal z

lemma reflection (hn : 1224 ≤ n) (hx : Fitted x) (i j : Fin n) :
    q x (i,j.rev) = q x (i,j) :=
  ((congrArg (fun y => q y (i,j)) (invariant hn hx)).trans (reflectPrice x i j)).symm

lemma qpos (hn : 1224 ≤ n) (x : Label n → ℝ) (e : Fin n × Fin n) : 0 < q x e := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact div_pos (exp_pos _) hn'

lemma qcap (hn : 1224 ≤ n) (hx : Fitted x) (e : Fin n × Fin n) :
    q x e ≤ exp (4*76)/(n:ℝ) := by
  have hu : QD.along x (labels e) ≤ 4*76 := by
    calc
      _ ≤ ∑ _i ∈ labels e, (76:ℝ) := sum_le_sum (fun i _ => (le_abs_self _).trans (hx.bounded i))
      _ = 4*76 := by simp
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr hu) (by positivity)

lemma hmin (hx : Fitted x) (k : D n) : exp (-76) ≤ h x k := by
  apply exp_le_exp.mpr
  unfold Simkin.posDiag Simkin.extendDiag
  split
  · exact (abs_le.mp (hx.bounded _)).1
  · norm_num

lemma balance_plus (hx : Fitted x) (k : D n) :
    h x k + (∑ e : Fin n × Fin n, if plus e.1 e.2 = k then q x e else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  by_cases hk : k.val < 2*n-1
  · have A := hx.balanced (.inr (.inr ⟨k.val,hk⟩))
    rw [load_xy] at A
    simpa [h,Simkin.posDiag,Simkin.extendDiag,hk,slacks,labels,Fin.ext_iff,plus,
      QD.Queens.plus,q,eq_comm] using A
  · have no (i j : Fin n) : plus i j ≠ k := by
      intro he
      have hh := congrArg Fin.val he
      simp only [plus] at hh
      omega
    simp [no,h,Simkin.posDiag,Simkin.extendDiag,hk]

lemma balance_minus (hn : 1224 ≤ n) (hx : Fitted x) (k : D n) :
    h x k + (∑ e : Fin n × Fin n, if minus e.1 e.2 = k then q x e else 0) = 1 := by
  rw [← balance_plus hx k]
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro j
  simp only [Fin.revPerm_apply,reflection hn hx,minus]

  rfl

lemma row (hx : Fitted x) (i : Fin n) : (∑ j, q x (i,j)) = 1 := by
  have H := hx.balanced (rowTag i)
  rw [load_row] at H
  simpa only [rowTag,slacks,zero_add,q] using H

lemma col (hx : Fitted x) (j : Fin n) : (∑ i, q x (i,j)) = 1 := by
  have H := hx.balanced (colTag j)
  rw [load_col] at H
  simpa only [colTag,slacks,zero_add,q] using H

lemma slack_eq (hx : Fitted x) (k : ℕ) :
    slack (fun i j => q x (i,j)) k = exp (Simkin.posDiag x k) := by
  by_cases hk : k < 2*n
  · have H := balance_plus hx ⟨k,hk⟩
    rw [Fintype.sum_prod_type] at H
    symm
    apply eq_sub_of_add_eq
    simpa [h,QueensEntropy.load,plus,Fin.ext_iff] using H
  · have no (i j : Fin n) : i.val + j.val ≠ k := by omega
    simp [slack,QueensEntropy.load,no,Simkin.posDiag,Simkin.extendDiag,
      show ¬k < 2*n-1 by omega]

lemma sum_extend (hn : 1224 ≤ n) (x : Label n → ℝ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ k ∈ range (2*n), g (Simkin.posDiag x k)) =
    ∑ k : Fin (2*n-1), g (x (.inr (.inr k))) := by
  have U := sum_range_succ (fun k => g (Simkin.posDiag x k)) (2*n-1)
  rw [show 2*n-1+1 = 2*n by omega] at U
  rw [U,← Fin.sum_univ_eq_sum_range (fun k => g (Simkin.posDiag x k)) (2*n-1)]
  have pad : Simkin.posDiag x (2*n-1) = 0 := by
    simp [Simkin.posDiag,Simkin.extendDiag]
  simp only [Simkin.pos_eval,pad,hg,add_zero]

lemma same_diag (hn : 1224 ≤ n) (hx : Fitted x) (k : Fin (2*n-1)) :
    x (.inr (.inl k)) = x (.inr (.inr k)) := congrFun (invariant hn hx) (.inr (.inl k))

private lemma weighted (hx : Fitted x) :
    (∑ i, ∑ j, q x (i,j) * QD.along x (labels (i,j))) +
      (∑ l : Diag n, exp (x (.inr l)) * x (.inr l)) = ∑ i, x i := by
  have E (i : Label n) : x i * QD.load (support univ) (prices x) i + slacks x i * x i = x i := by
    linarith only [congrArg (fun t => x i * t) (hx.balanced i)]
  have sumE := sum_congr (s₁:=univ) rfl (fun i _ => E i)
  rw [sum_add_distrib, QD.dot_load, Fintype.sum_sum_type (fun i => slacks x i * x i),cells] at sumE
  simpa only [slacks,zero_mul,sum_const_zero,zero_add,q] using sumE

private lemma reduced_eq (hn : 1224 ≤ n) (hx : Fitted x) :
    reduced n x = -2*(n:ℝ) - ∑ i, x i := by
  rw [reduced,objective,cell_total x hx.balanced,diag_total (by omega) x hx.balanced]
  ring

lemma cell_log (hn : 1224 ≤ n) (x : Label n → ℝ) (e : Fin n × Fin n) :
    log (n * q x e) = QD.along x (labels e) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [q,prices,mul_div_cancel₀ _ hn'.ne',log_exp]

lemma attained (hn : 1224 ≤ n) (hx : Fitted x) :
    3 + (∑ i, x i)/(n:ℝ) ∈ Border.costs := by
  refine ⟨n,by omega,fun i j => q x (i,j),fun i j => qpos hn _ _,row hx,col hx,
    reflection hn hx,?_,?_⟩
  · intro k
    change 0 < slack (fun i j => q x (i,j)) k
    rw [slack_eq hx]
    exact exp_pos _
  · change 3 + (∑ i, x i)/(n:ℝ) =
      3 + ((∑ i, ∑ j, q x (i,j)*log (n*q x (i,j))) +
        2 * ∑ k ∈ range (2*n), slack (fun i j => q x (i,j)) k *
          log (slack (fun i j => q x (i,j)) k)) / n
    simp only [slack_eq hx,log_exp,cell_log hn]
    rw [sum_extend hn x (fun y => exp y * y) (by simp)]
    have W := weighted hx
    simp only [Diag,Fintype.sum_sum_type,same_diag hn hx,←two_mul] at W
    rw [W]
    simp only [Label,Fintype.sum_sum_type,same_diag hn hx,←two_mul]

theorem upper (hn : 1224 ≤ n) (hx : Fitted x) :
    reduced n x ≤ n*(1-Border.alpha) := by
  have H : Border.alpha ≤ 3 + (∑ i, x i)/(n:ℝ) :=
    csInf_le Border.bounded_below (attained hn hx)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have b := (le_div_iff₀ hn').mp (show Border.alpha-3 ≤ (∑ i, x i)/(n:ℝ) by linarith)
  rw [reduced_eq hn hx]
  linarith only [b]

lemma log_q (hn : 1224 ≤ n) (hx : Fitted x) (i j : Fin n) :
    log (q x (i,j)) = x (rowTag i) + x (colTag j) + log (h x (plus i j)) +
      log (h x (minus i j)) - log n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := cell_log hn x (i,j)
  rw [log_mul hn'.ne' (qpos hn x (i,j)).ne',along_xy] at he
  have ha : (plus i j).val = (QD.Queens.plus (i,j)).val := rfl
  have hb : (minus i j).val = (diff (i,j)).val := by
    simp [minus,plus,diff,Fin.val_rev]; omega
  rw [h,h,log_exp,log_exp,ha,hb,Simkin.pos_eval,Simkin.pos_eval]
  rw [same_diag hn hx] at he
  linarith only [he]

lemma log_h (hn : 1224 ≤ n) (x : Label n → ℝ) :
    (∑ k : D n, log (h x k)) = ∑ k : Fin (2*n-1), x (.inr (.inr k)) := by
  simp only [h,log_exp]
  rw [Fin.sum_univ_eq_sum_range (Simkin.posDiag x)]
  exact sum_extend hn x (fun y => y) rfl

lemma complement (f : Fin n → D n) (hf : Function.Injective f) (w : D n → ℝ) :
    (∑ i, w (f i)) + (∑ k : D n, if ∃ i, f i = k then 0 else w k) = ∑ k, w k := by
  rw [← sum_image (f:=w) hf.injOn]
  have C : univ.image f = univ.filter (fun k => ∃ i, f i = k) := by
    ext k
    simp
  rw [C,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun k _ => by split <;> simp

theorem cost (hn : 1224 ≤ n) (hx : Fitted x) (U : QueensEntropy.Board n) :
    (∑ i, log (q x (i,U.val i))) +
    (∑ k : D n, if ∃ i, plus i (U.val i) = k then 0 else log (h x k)) +
    (∑ k : D n, if ∃ i, minus i (U.val i) = k then 0 else log (h x k)) =
    -reduced n x - 2*n - n*log n := by
  have P := complement _ (plus_inj U) (fun k => log (h x k))
  have M := complement _ (minus_inj U) (fun k => log (h x k))
  rw [log_h hn] at P M
  simp only [log_q hn hx,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [Equiv.sum_comp U.val (fun j => x (colTag j)),reduced_eq hn hx]
  simp only [Label,Fintype.sum_sum_type,rowTag,colTag,same_diag hn hx]
  linarith only [P,M]

end Border.Price

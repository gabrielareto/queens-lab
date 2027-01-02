import Board

/- Finite-dimensional entropy comparison, for any trial and comparison price. -/
noncomputable section
namespace AlphaBoard
open Finset Real QD.Queens QD.Queens.StartFit QueenCertificate
variable {n : ℕ}

theorem axisPair (g : Fin n → Fin n → ℝ) (y : Label n → ℝ)
    (hr : ∀ i, ∑ j, g i j = 1) (hc : ∀ j, ∑ i, g i j = 1) :
    (∑ i, ∑ j, g i j * (y (rowTag i) + y (colTag j))) =
      ∑ a : Fin n ⊕ Fin n, y (.inl a) := by
  simp only [mul_add, sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_mul,hr,one_mul]
    rfl
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,hc,one_mul]
    rfl

theorem diagPair (g : Fin n → Fin n → ℝ) (y : Label n → ℝ) :
    (∑ l, project g l * y (.inr l)) =
    ∑ i, ∑ j, g i j *
      (y (.inr (.inl (diff (i,j)))) + y (.inr (.inr (QD.Queens.plus (i,j))))) := by
  simp only [project, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [Diag,Fintype.sum_sum_type,labels,ite_mul,mul_add]

theorem balancePair (g : Fin n → Fin n → ℝ) (h : Diag n → ℝ) (y : Label n → ℝ)
    (hr : ∀ i, ∑ j, g i j = 1) (hc : ∀ j, ∑ i, g i j = 1)
    (hd : ∀ l, h l + project g l = 1) :
    (∑ i, ∑ j, g i j * QD.along y (labels (i,j))) +
      (∑ l, h l * y (.inr l)) = ∑ a, y a := by
  have B : (∑ l, project g l * y (.inr l)) + (∑ l, h l * y (.inr l)) =
      ∑ l : Diag n, y (.inr l) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [← add_mul, add_comm, hd, one_mul]
  have C : (∑ i, ∑ j, g i j * QD.along y (labels (i,j))) =
      (∑ a : Fin n ⊕ Fin n, y (.inl a)) + ∑ l, project g l * y (.inr l) := by
    rw [← axisPair g y hr hc, diagPair]
    simp only [along_xy,mul_add,sum_add_distrib,add_assoc]
  rw [C,add_assoc, B]
  exact (Fintype.sum_sum_type y).symm

/-- Convex conjugacy with the repaired trial as test weight. -/
theorem one_term {x y w a : ℝ} (ha : 0 < a) (hx : a ≤ exp x) (hw : a ≤ w) :
    exp x - exp y + w * (y - x) ≤ (w - exp x)^2 / (2*a) := by
  have h := D_nonneg (ha.le.trans hw) (exp_pos y)
  have k := D_upper ha hw hx
  rw [D,Real.log_exp] at h k
  linarith only [h,k]

theorem cell_term {z y : Label n → ℝ} {w : ℝ} {i j : Fin n}
    (hn : 0 < (n : ℝ)) (hz : 77/1000 ≤ n * cell z i j) (hw : 77/1000 ≤ n * w) :
    cell z i j - cell y i j +
    w * (QD.along y (labels (i,j)) - QD.along z (labels (i,j))) ≤
    n * ((w-cell z i j)^2 / (2*(77/1000))) := by
  have eq (b : Label n → ℝ) : exp (QD.along b (labels (i,j))) = n * cell b i j := by
    rw [cell,prices,mul_div_cancel₀ _ hn.ne']
  have hh := one_term (y := QD.along y (labels (i,j))) (by norm_num : (0:ℝ) < 77/1000)
    (hz.trans_eq (eq z).symm) hw
  rw [eq z,eq y] at hh
  apply le_of_mul_le_mul_left _ hn
  convert hh using 1 <;> ring

theorem expansion (z : Label n → ℝ) :
    objective z = (∑ i, ∑ j, cell z i j) + (∑ l, vac z l) - ∑ a, z a := by
  rw [objective,cells]
  rfl
/-- The gap to every possible dual objective is controlled by one repair.
    No stationarity or symmetry is required for the trial. -/
theorem dual_difference (hn : 0 < (n : ℝ)) (z y : Label n → ℝ)
    {u : Fin n → Fin n → ℝ} {v : Diag n → ℝ} (h : Repair z u v) :
    objective z - objective y ≤ (n:ℝ) * (28/10^130) := by
  let g := fun i j => cell z i j + u i j
  let w := fun l => vac z l + v l
  have B (a : Label n → ℝ) := balancePair g w a h.row h.col h.diag
  have C : (∑ i, ∑ j, (cell z i j - cell y i j +
      (g i j * QD.along y (labels (i,j)) - g i j * QD.along z (labels (i,j))))) ≤
      ∑ i, ∑ j, (n:ℝ) * ((u i j)^2 / (2*(77/1000))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have t := cell_term (z:=z) (y:=y) hn (h.cellmin i j).1 (h.cellmin i j).2
    simpa only [g, mul_sub, add_sub_cancel_left] using t
  have H : (∑ l, (vac z l - vac y l +
      (w l * y (.inr l) - w l * z (.inr l)))) ≤ ∑ l, (v l)^2 / (2*(173/1000)) := by
    refine sum_le_sum fun l _ => ?_
    have t := one_term (x:=z (.inr l)) (y:=y (.inr l)) (w:=w l)
      (by norm_num : (0:ℝ)<173/1000) (h.vacmin l).1 (h.vacmin l).2
    simpa only [w,vac,mul_sub,add_sub_cancel_left] using t
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div] at C H
  have CS := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.cell2
    (by norm_num : (0:ℝ) ≤ 2*(77/1000))) hn.le
  have HS := div_le_div_of_nonneg_right h.vac2 (by norm_num : (0:ℝ) ≤ 2*(173/1000))
  rw [expansion, expansion, ← B y, ← B z]
  have m : (2/10^130 / (2*(77/1000)) + 5/10^130 / (2*(173/1000)):ℝ) ≤
      28/10^130 := by norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left m hn.le)
  rw [mul_add, ← mul_div_assoc (n:ℝ) (5/10^130)]
  convert add_le_add (C.trans CS) (H.trans HS) using 1 <;> ring

theorem bracketing {x z : Label n → ℝ} (hn : 1224 ≤ n) (hx : Fitted x)
    {u : Fin n → Fin n → ℝ} {v : Diag n → ℝ} (h : Repair z u v) :
    Border.Approx.A z - Border.K / (n:ℝ)^2 ≤ Border.alpha ∧
    Border.alpha ≤ Border.Approx.A z + 28/10^130 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo : Border.Approx.A z ≤ Border.Approx.A x := by
    unfold Border.Approx.A reduced
    gcongr
    exact hx.optimal z
  have hup : Border.Approx.A x - Border.Approx.A z ≤ 28/10^130 := by
    unfold Border.Approx.A reduced
    rw [sub_sub_sub_cancel_left, ← sub_div, div_le_iff₀ hn']
    linarith only [dual_difference hn' z x h]
  have bd := Border.Approx.bounds hn hx
  constructor <;> linarith only [hlo,hup,bd.1,bd.2]
end AlphaBoard
#print axioms AlphaBoard.bracketing

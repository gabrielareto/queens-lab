import SumPower

/-! A transfer lemma for a single polynomial piece, with at most one exceptional
sample. This permits either convention at a seam, and a padded endpoint. -/
namespace AlphaBoard.Pieces
open Finset GridRule
set_option exponentiation.threshold 2048

def mean {m : ℕ} (f : Fin m → ℚ) : ℚ := (∑ i, f i) / m

theorem mean_error {m : ℕ} (hm : 0 < m) (f g : Fin m → ℚ) (η : ℚ)
    (h : ∀ i, |f i-g i| ≤ η) : |mean f-mean g| ≤ η := by
  have hp := Nat.cast_pos (α:=ℚ) |>.mpr hm
  rw [mean,mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]))

theorem mean_exception {m : ℕ} (hm : 0 < m) (f g : Fin m → ℚ) (η A : ℚ)
    (k : Fin m) (h : ∀ i, |f i-g i| ≤ η + if i=k then A else 0) :
    |mean f-mean g| ≤ η + A / m := by
  have hp : (0:ℚ) < m := Nat.cast_pos.mpr hm
  rw [mean,mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun i _ => h i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq' _ k (fun _ => A), ite_eq_left (mem_univ _),add_mul,div_mul_cancel₀ _ hp.ne',mul_comm]

def tol : ℚ := 2/10^135

/-- Two local obligations. Only one sample may use the large endpoint allowance.
The second comparison uses the 214 actual rational nodes and weights. -/
def Match {m : ℕ} (t : ℚ) (f : Fin m → ℚ) (target : ℚ) : Prop :=
  ∃ (c : ℕ → ℚ) (k : Fin m),
    (∑ j ∈ range 427, |c j|) ≤ 10^12 ∧
    (∀ i, |f i - poly 427 c (((i.val:ℚ)+t)/m)| ≤ 11/10^136 +
      if i=k then 10^12 else 0) ∧
    |average outerRule (poly 427 c) - target| ≤ 1/10^136

private theorem cost {m : ℕ} (hm : 2^1016 ≤ m) :
    (11/10^136 + 10^12/(m:ℚ)) + 10^12/m +
      10^12*(258/(L:ℚ)) + 1/10^136 ≤ tol := by
  have h : (2:ℚ)^1016 ≤ m := by exact_mod_cast hm
  have h' := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 10^12 by norm_num)
    (show (0:ℚ) < 2^1016 by norm_num) h
  have small : (11/10^136 + 10^12/(2:ℚ)^1016) + 10^12/2^1016 +
      10^12*(258/(L:ℚ)) + 1/10^136 ≤ tol := by decide +kernel
  linarith only [h',small]

theorem local_transfer {m : ℕ} (hm : 2^1016 ≤ m) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    {f : Fin m → ℚ} {w : ℚ} (h : Match t f w) : |mean f-w| ≤ tol := by
  obtain ⟨c,k,norm,fit,hq⟩ := h
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  let g (i : Fin m) := poly 427 c (((i.val:ℚ)+t)/m)
  have a := mean_exception mp f g (11/10^136) (10^12) k fit
  have b : |mean g-integralPoly 427 c| ≤ 10^12/(m:ℚ) :=
    (grid_bound mp t ht hu 427 c).trans (div_le_div_of_nonneg_right norm (Nat.cast_nonneg _))
  have d : |integralPoly 427 c-average outerRule (poly 427 c)| ≤ 10^12*(258/(L:ℚ)) := by
    rw [abs_sub_comm]
    exact (outer_bound c).trans (mul_le_mul_of_nonneg_right norm (by positivity))
  apply le_trans _ (cost hm)
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add
      ((abs_sub_le _ _ _).trans (add_le_add a b)) d)) hq)

def decom {n b m : ℕ} (e : b*m=n) : Fin b × Fin m ≃ Fin n :=
  finProdFinEquiv.trans (finCongr e)

theorem split_mean {n b m : ℕ} (e : b*m=n) (f : Fin n → ℚ) :
    mean f = mean (fun j : Fin b => mean (fun i : Fin m => f (decom e (j,i)))) := by
  unfold mean
  rw [← Equiv.sum_comp (decom e) f, Fintype.sum_prod_type, ← sum_div]
  have en : (n:ℚ) = (b:ℚ)*m := by exact_mod_cast e.symm
  rw [en,div_mul_eq_div_div_swap]

theorem panel_transfer {n b m : ℕ} (e : b*m=n) (hb : 0 < b) (hm : 2^1016 ≤ m)
    {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1) (f : Fin n → ℚ) (w : Fin b → ℚ)
    (h : ∀ j, Match t (fun i => f (decom e (j,i))) (w j)) :
    |mean f-mean w| ≤ tol := by
  rw [split_mean e]
  exact mean_error hb _ _ tol fun i => local_transfer hm ht hu (h i)

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.local_transfer
#print axioms AlphaBoard.Pieces.panel_transfer

import RationalBoard
import LogSeries
import Comparison

namespace AlphaBoard
open Real Finset QD.Queens QD.Queens.StartFit
variable {n : ℕ}

def qvalue (q : Label n → ℚ) : ℚ :=
  1 - ((∑ i, ∑ j, qcell q i j) + (∑ l, qvac q l) - (∑ a, logSeries (q a)) -
    (4*(n:ℚ) - 2) - n) / n

lemma cardinal (n : ℕ) : Fintype.card (Label n) ≤ 6*n := by
  simp only [Label,Fintype.card_sum,Fintype.card_fin]
  omega

lemma sumlog (q : Label n → ℚ) (hq : GoodFactors q) :
    |(∑ l, logged q l) - (∑ l, (logSeries (q l) : ℝ))| ≤
      (n:ℝ) * (6/10^135) := by
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (l) := log_enclosed _ (hq l).1 (hq l).2
  apply le_trans (sum_le_sum (s:=univ) (fun l _ => he l))
  rw [sum_const, nsmul_eq_mul,card_univ]
  have hn : (Fintype.card (Label n):ℝ) ≤ 6*n := by exact_mod_cast cardinal n
  linarith only [hn]

theorem value_error (hn : 0 < (n:ℝ)) {q : Label n → ℚ} (hq : GoodFactors q) :
    |Border.Approx.A (logged q) - (qvalue q:ℝ)| ≤ 6/10^135 := by
  have E : Border.Approx.A (logged q) - (qvalue q:ℝ) =
      ((∑ l, logged q l) - (∑ l, (logSeries (q l) : ℝ))) / n := by
    rw [Border.Approx.A,reduced,expansion]
    simp only [qvalue, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, cast_cell hq, qvac, cast_vac hq]
    ring
  rw [E,abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm (6/10^135:ℝ) (n:ℝ)]
  exact sumlog q hq

end AlphaBoard
#print axioms AlphaBoard.value_error

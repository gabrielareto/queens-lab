import Table129
import Sampling
import Value
import Reduction

namespace AlphaBoard
open Finset QD.Queens QD.Queens.StartFit
set_option maxHeartbeats 1600000

def trial : Label side → ℚ := sample axialData slantData

theorem data_pass : Bands axialData slantData :=
  ⟨axialData_bounds,slantData_bounds⟩

theorem factors_pass : GoodFactors trial := good_sample data_pass

theorem cells_pass (i j : Fin side) : 771/10000 ≤ side * qcell trial i j :=
  lower_sample_cell data_pass i j

theorem slants_pass (l : Diag side) : 1731/10000 ≤ qvac trial l :=
  le_trans (by norm_num : (1731:ℚ)/10000 ≤ 1734/10000) (dg_bound (n:=side) data_pass l).1

def PriceBand (q : Label side → ℚ) : Prop :=
  (1000*(Rate129.mantissa:ℚ)+641)/10^131 ≤ qvalue q ∧
  qvalue q ≤ (1000*(Rate129.mantissa:ℚ)+643)/10^131

instance (q : Label side → ℚ) : Decidable (PriceBand q) := by
  unfold PriceBand
  infer_instance

theorem price_test {q : Label side → ℚ} (hq : GoodFactors q) (ht : QTests q)
    (hp : PriceBand q) : FiniteTest := by
  refine ⟨logged q,cast_tests hq ht,?_⟩
  have hn : 0 < (side : ℝ) := by unfold side; positivity
  have hx := abs_le.mp (value_error hn hq)
  have hlo : (1000*(Rate129.mantissa:ℝ)+641)/10^131 ≤ (qvalue q:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp.1
  have hhi : (qvalue q:ℝ) ≤ (1000*(Rate129.mantissa:ℝ)+643)/10^131 := by
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp.2
  constructor <;> linarith only [hlo,hhi,hx.1,hx.2]

theorem selected (h : QTests trial) (b : PriceBand trial) : Rate129.Goal :=
  reduction (price_test factors_pass h b)

end AlphaBoard
#print axioms AlphaBoard.factors_pass
#print axioms AlphaBoard.cells_pass
#print axioms AlphaBoard.slants_pass
#print axioms AlphaBoard.price_test
#print axioms AlphaBoard.selected

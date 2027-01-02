import Window
import Fiber
import Continuity

/-! No pointwise tests are needed for this particular table. -/
namespace AlphaBoard
open QD.Queens

def rowSquare : Prop := (∑ i, (qrowErr trial i)^2) ≤ (side:ℚ)/10^130
def plusSquare : Prop :=
  (∑ k : Fin (2*side-1), (qdiagErr trial (.inr k))^2) ≤ (side:ℚ)/(2*10^134)
def Three : Prop := rowSquare ∧ plusSquare ∧ PriceBand trial

theorem side_pos : 0 < side := by unfold side; positivity

theorem row_maximum (s : rowSquare) :
    ∀ i, |qrowErr trial i| ≤ 1/100000 := by
  refine max_of_energy side_pos le_rfl _ (le_trans s ?_)
    (row_change side_pos factors_pass trial_changes)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by norm_num)

theorem plus_maximum (s : plusSquare) :
    ∀ k : Fin (2*side-1), |qdiagErr trial (.inr k)| ≤ 1/100000 := by
  have hn := side_pos
  refine max_of_energy hn (show side ≤ 2*side-1 by omega)
    (fun k : Fin (2*side-1) => qdiagErr trial (.inr k)) (le_trans s ?_)
    (plus_change hn factors_pass trial_changes)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by norm_num)

theorem check_iff_three : Check ↔ Three := by
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2.1,h.2⟩
  · rintro ⟨r,p,b⟩
    exact ⟨⟨r,p,row_maximum r,plus_maximum p⟩,b⟩

theorem three_suffice (h : Three) : Rate129.Goal :=
  conditional_digits (check_iff_three.mpr h)

end AlphaBoard
#print axioms AlphaBoard.row_maximum
#print axioms AlphaBoard.plus_maximum
#print axioms AlphaBoard.check_iff_three
#print axioms AlphaBoard.three_suffice

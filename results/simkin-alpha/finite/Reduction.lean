import Target
import MatrixFix
import DiagFix
import Comparison
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

noncomputable section
namespace AlphaBoard
open Real QD.Queens QD.Queens.StartFit
variable {n : ℕ}

theorem fix_all (hn : 0 < (n : ℝ)) (z : Label n → ℝ) (h : Tests z) :
    ∃ u v, Repair z u v := by
  obtain ⟨u,hr,hc,hm,hu,hb⟩ := matrix_fix hn z h
  obtain ⟨v,hd,hs,hv⟩ := diag_fix hn z h u hu hb
  exact ⟨u,v,hr,hc,hd,hm,hs,hu,hv⟩

theorem finite_gap {z : Label n → ℝ} (hn : 1224 ≤ n) (h : Tests z) :
    Border.Approx.A z - Border.K / (n:ℝ)^2 ≤ Border.alpha ∧
    Border.alpha ≤ Border.Approx.A z + 28/10^130 := by
  obtain ⟨x,hx⟩ := fittedAllOrders hn
  obtain ⟨u,v,r⟩ := fix_all (by exact_mod_cast (show 0 < n by omega)) z h
  exact bracketing hn hx r

theorem size_loss : Border.K / (side:ℝ)^2 ≤ 1/10^131 := by
  apply le_trans (div_le_div_of_nonneg_right QueenGrid.capK (sq_nonneg _))
  norm_num [side]

theorem precise (h : FiniteTest) :
    (1000*(Rate129.mantissa:ℝ) + 639)/10^131 ≤ Border.alpha ∧
    Border.alpha ≤ (1000*(Rate129.mantissa:ℝ) + 924)/10^131 := by
  obtain ⟨z,t,a,b⟩ := h
  have hs : 1224 ≤ side := by norm_num [side]
  obtain ⟨h₁,h₂⟩ := finite_gap hs t
  constructor
  · have L := (sub_le_sub a size_loss).trans h₁
    convert L using 1
    ring
  · apply le_trans h₂
    exact (add_le_add_left b _).trans (by apply le_of_eq; ring)

theorem identify {c : ℝ} : Rate129.rate c ↔ c = Border.alpha := by
  change IndependentTarget.rate c ↔ _
  simp only [IndependentTarget.rate,IndependentTarget.count_eq]
  exact ⟨fun h => Border.rate_unique h,fun h => h.symm ▸ Border.simkin_rate⟩

theorem unique_rate : ∃! c, Rate129.rate c :=
  ⟨Border.alpha,identify.mpr rfl,fun _ h => identify.mp h⟩

theorem rounding {c : ℝ} {M : ℕ}
    (hl : (1000*(M:ℝ)+639)/10^131 ≤ c)
    (hu : c ≤ (1000*(M:ℝ)+924)/10^131) :
    ⌊c*10^128⌋ = (M:ℤ) ∧ ⌊c*10^128+1/2⌋ = (M:ℤ)+1 := by
  rw [Int.floor_eq_iff,Int.floor_eq_iff]
  norm_num
  constructor <;> constructor <;> linarith only [hl,hu]

theorem reduction : Reduction := by
  intro h
  refine ⟨unique_rate, fun c hc => ?_⟩
  rw [identify.mp hc]
  exact rounding (precise h).1 (precise h).2
end AlphaBoard

#print axioms AlphaBoard.finite_gap
#print axioms AlphaBoard.precise
#print axioms AlphaBoard.identify
#print axioms AlphaBoard.unique_rate
#print axioms AlphaBoard.reduction

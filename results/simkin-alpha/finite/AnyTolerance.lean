import RationalGrid
namespace QueenGrid
open Real QD.Queens QD.Queens.StartFit

def board (d : ℕ) := 1224 + 2^760*d

def bracket (d : ℕ) : ℚ × ℚ :=
  let v := estimate (board d) d
  (v - 1/(d:ℚ),v + 12/(d:ℚ))

def precision (ε : ℚ) : ℕ := ⌊13/ε⌋₊+1
def compute (ε : ℚ) : ℚ × ℚ := bracket (precision ε)

lemma capK : Border.K ≤ ((2:ℝ)^760)^2 := by
  have he : exp (1/2) ≤ 2 := by
    have hh := Real.add_one_le_exp (-(1/2))
    rw [exp_neg] at hh
    have hp := mul_le_mul_of_nonneg_left hh (exp_pos (1/2)).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at hp
    linarith
  have hk : Border.K = exp 760 := by
    unfold Border.K
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub]
    norm_num
  have e : exp 760 = (exp (1/2)^760)^2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  rw [hk,e]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he _) _

theorem finite_error {n d : ℕ} (hn : 1224 ≤ n) (hd : 0 < d) (size : 2^760*d ≤ n) :
    (estimate n d:ℝ) - 1/(d:ℝ) ≤ Border.alpha ∧
    Border.alpha ≤ (estimate n d:ℝ) + 12/(d:ℝ) := by
  obtain ⟨x,hx⟩ := fittedAllOrders hn
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have size' : (2:ℝ)^760*d ≤ n := by exact_mod_cast size
  have hK : Border.K/(n:ℝ)^2 ≤ 1/(d:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) dp,one_mul]
    calc
      _ ≤ ((2:ℝ)^760)^2*d := mul_le_mul_of_nonneg_right capK dp.le
      _ ≤ ((2:ℝ)^760)^2*(d:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hd) (by decide)) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) size' _
  obtain ⟨hx0,hx1⟩ := Border.Approx.bounds hn hx
  have h0 := low hx hd
  have h1 := high hx hd
  unfold estimate
  push_cast
  unfold Border.Approx.A reduced at hx0 hx1
  constructor
  · have a := hx1.trans hK
    have h : (objective x - (4*n-2) - n)/(n:ℝ) ≤
        ((minimum n d:ℝ) - (4*n-2) - n)/(n:ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [h0]) np.le
    linarith only [h,a]
  · have h : ((minimum n d:ℝ) - (4*n-2) - n)/(n:ℝ) ≤
        (objective x - (4*n-2) - n)/(n:ℝ) + 12/(d:ℝ) := by
      rw [show ∀ u v : ℝ, u/(n:ℝ) + v = (u + n*v)/n from fun u v => by field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [h1]) np.le
    linarith only [h,hx0]

theorem bracket_contains {d : ℕ} (hd : 0 < d) :
    ((bracket d).1:ℝ) ≤ Border.alpha ∧ Border.alpha ≤ ((bracket d).2:ℝ) := by
  have g := finite_error (n:=board d) (by exact Nat.le_add_right _ _) hd (Nat.le_add_left _ _)
  simp only [bracket, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
  exact g

theorem width {ε : ℚ} (hε : 0 < ε) :
    (compute ε).2 - (compute ε).1 < ε := by
  have hp : (0:ℚ) < precision ε := by unfold precision; positivity
  have hm : 13/ε < (precision ε:ℚ) := by
    unfold precision
    push_cast
    exact Nat.lt_floor_add_one _
  have h : 13/(precision ε:ℚ) < ε := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hε).mp hm
  simp only [compute,bracket]
  convert h using 1
  ring

theorem arbitrary {c : ℝ} (hc : Border.rate c) (ε : ℚ) (hε : 0 < ε) :
    ((compute ε).1:ℝ) ≤ c ∧ c ≤ ((compute ε).2:ℝ) ∧ (compute ε).2 - (compute ε).1 < ε := by
  rw [Border.rate_unique hc]
  have h := bracket_contains (d:=precision ε) (Nat.succ_pos _)
  exact ⟨h.1,h.2,width hε⟩

theorem certified :
    ∃ c : ℝ, Border.rate c ∧ ∀ ε : ℚ, 0 < ε →
    ((compute ε).1:ℝ) ≤ c ∧ c ≤ ((compute ε).2:ℝ) ∧ (compute ε).2 - (compute ε).1 < ε :=
  ⟨Border.alpha, Border.simkin_rate, arbitrary Border.simkin_rate⟩
end QueenGrid
#print axioms QueenGrid.certified
#print axioms QueenGrid.arbitrary
#print QueenGrid.compute
#print Border.rate
#print Green97.IsQueens
#print Green97.numQueens

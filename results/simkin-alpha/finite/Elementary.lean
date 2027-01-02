import IntLemma
import Bundle
namespace PieceCert
set_option exponentiation.threshold 2048

theorem D_pos : 0 < (D:ℝ) := by norm_num [D]
theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem unit_cast : (unit:ℚ) = (AlphaBoard.Pieces.unit:ℚ) := by
  norm_num [unit,AlphaBoard.Pieces.unit]
theorem D_cast : (D:ℚ) = (AlphaBoard.scale:ℚ) := by
  norm_num [D,AlphaBoard.scale]
theorem Zscale : (S:ℚ) = 2^208*(D:ℚ) := by norm_num [S,D]

theorem residual_bound {p g r : List ℤ} {x : ℝ}
    (hr : (sizeZ r:ℤ)*10^144 ≤ S*D)
    (hid : ev p x * ev (diffZ g) x - (S:ℝ) * ev (diffZ p) x = ev r x)
    (he : |ev r x| ≤ (sizeZ r:ℝ)) :
    |ev p x/(D:ℝ) * (ev (diffZ g) x/(S:ℝ)) - ev (diffZ p) x/(D:ℝ)| ≤ 1/10^144 := by
  have hp := D_pos
  have hs := S_pos
  have L : (sizeZ r:ℝ) * 10^144 ≤ (S:ℝ)*D := by exact_mod_cast hr
  have eq : ev p x/(D:ℝ) * (ev (diffZ g) x/(S:ℝ)) - ev (diffZ p) x/(D:ℝ) =
      ev r x / ((S:ℝ)*D) := by rw [← hid]; field_simp
  rw [eq,abs_div,abs_of_pos (mul_pos hs hp),div_le_div_iff₀ (mul_pos hs hp) (by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_right he (by norm_num)).trans L

theorem make_bounds (p : List ℤ)
    (hu : (sizeZ p:ℤ) ≤ 6*D) (hl : D ≤ 6*(p.headD 0-(sizeZ p.tail:ℤ)))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ q : List ℤ, |ev q x| ≤ (sizeZ q:ℝ)) :
    1/6 ≤ ev p x / (D:ℝ) ∧ ev p x / (D:ℝ) ≤ 6 := by
  have hp := D_pos
  constructor
  · rw [le_div_iff₀ hp]
    cases p with
    | nil => norm_num [D,sizeZ] at hl
    | cons a q =>
      change D ≤ 6*(a-(sizeZ q:ℤ)) at hl
      have hh : (D:ℝ) ≤ 6*((a:ℝ)-sizeZ q) := by exact_mod_cast hl
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp (he q)).1 hx.1
      have hb := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α:=ℝ) (sizeZ q))
      change 1/6*(D:ℝ) ≤ (a:ℝ)+x*ev q x
      linarith only [hh,ha,hb]
  · rw [div_le_iff₀ hp]
    exact (le_abs_self _).trans ((he p).trans (by exact_mod_cast hu))

end PieceCert

import AnchorData
import IntLemma

namespace PieceCert
open Finset
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

private theorem floor_error (a d : ℤ) (hd : 0 < d) :
    |(a:ℝ)/(d:ℝ) - ((a / d : ℤ):ℝ)| ≤ 1 := by
  have hp := Int.cast_pos (R:=ℝ) |>.mpr hd
  have hl : ((a / d : ℤ):ℝ) ≤ (a:ℝ) / d := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hd.ne'
  have hu : (a:ℝ) / d ≤ ((a / d : ℤ):ℝ) + 1 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hd).le
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]

private noncomputable def segment (x : ℝ) (i n : ℕ) : ℝ :=
  ∑ j ∈ range n, x^(j+1) / ((i:ℝ) + j + 1)

private theorem segment_step (x : ℝ) (i n : ℕ) :
    segment x i (n+1) = x * (1 / ((i:ℝ)+1) + segment x (i+1) n) := by
  rw [segment, sum_range_succ', add_comm, segment, mul_add, mul_sum]
  congr 1
  · simp [div_eq_mul_inv]
  · apply sum_congr rfl
    intro j _
    rw [Nat.cast_succ, Nat.cast_succ, pow_succ _ (j+1), ← mul_div_assoc]
    ring_nf

private theorem step_error {x s r u q v z : ℝ} (hx : |x| ≤ 1/3)
    (hq : |s/r - q| ≤ 1) (hv : |s*u - v| ≤ 2) (hz : |x*(q+v) - z| ≤ 1) :
    |s*(x*(1/r + u)) - z| ≤ 2 := by
  have sum : |(s/r - q) + (s*u - v)| ≤ 3 :=
    (abs_add_le _ _).trans ((add_le_add hq hv).trans (by norm_num))
  apply (abs_sub_le _ (x*(q+v)) _).trans
  rw [show s*(x*(1/r + u)) - x*(q+v) = x*((s/r-q) + (s*u-v)) by ring, abs_mul]
  exact (add_le_add (mul_le_mul hx sum (abs_nonneg _) (by norm_num)) hz).trans (by norm_num)

/-- Uniform error in integer units, independent of the number of terms. -/
private theorem horner_error (p d : ℤ) (hd : 0 < d) (hx : |(p:ℝ) / d| ≤ 1/3)
    (i n : ℕ) :
    |(S:ℝ)*segment ((p:ℝ)/d) i n - (hornerLog p d i n:ℝ)| ≤ 2 := by
  induction n generalizing i with
  | zero => simp [segment, hornerLog]
  | succ n ih =>
    rw [segment_step, hornerLog]
    have hq := floor_error S ((i:ℤ)+1) (by positivity)
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hq
    have hz := floor_error (p * (S / ((i:ℤ)+1) + hornerLog p d (i+1) n)) d hd
    rw [Int.cast_mul, Int.cast_add, ← div_mul_eq_mul_div] at hz
    exact step_error hx hq (ih (i+1)) hz

private theorem tail_error (x : ℝ) (hx : |x| ≤ 1/3) :
    |segment x 0 320 + Real.log (1-x)| ≤ 1/10^150 := by
  have b := Real.abs_log_sub_add_sum_range_le
    (lt_of_le_of_lt hx (by norm_num : (1:ℝ)/3 < 1)) 320
  simp only [segment, Nat.cast_zero, zero_add]
  apply b.trans
  calc
    _ ≤ ((1:ℝ)/3)^(320+1) / (2/3) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by norm_num)
        (by linarith only [hx])
    _ ≤ _ := by norm_num

private theorem scale_pos : 0 < (S:ℝ) := by
  exact Int.cast_pos.mpr (by decide +kernel)

private theorem round_budget : 2 / (S:ℝ) ≤ 1/10^150 := by
  apply (div_le_div_iff₀ scale_pos (by positivity : 0 < (10:ℝ)^150)).mpr
  exact_mod_cast (show (2:ℤ)*10^150 ≤ 1*S by decide +kernel)

private theorem logZ_error (a d : ℤ) (hd : 0 < d) (hl : 2*d ≤ 3*a) (hu : 3*a ≤ 4*d) :
    |Real.log ((a:ℝ)/d) - (logZ a d:ℝ)/(S:ℝ)| ≤ 2/10^150 := by
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  have hx : |((d-a:ℤ):ℝ)/d| ≤ 1/3 := by
    have low : (2:ℝ)*d ≤ 3*a := by exact_mod_cast hl
    have high : (3:ℝ)*a ≤ 4*d := by exact_mod_cast hu
    rw [Int.cast_sub, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> linarith only [low, high]
  have te := tail_error _ hx
  have eq : 1 - ((d-a:ℤ):ℝ)/d = (a:ℝ)/d := by
    rw [Int.cast_sub, sub_div, div_self hp.ne', sub_sub_cancel]
  rw [eq, add_comm, ← sub_neg_eq_add] at te
  have he := horner_error (d-a) d hd hx 0 320
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add te ?_).trans (show (1:ℝ)/10^150 + 1/10^150 ≤ 2/10^150 by norm_num)
  rw [logZ, Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
  apply le_trans _ round_budget
  rw [← mul_div_cancel_left₀ (segment _ _ _) scale_pos.ne', div_sub_div_same,
    abs_div, abs_of_pos scale_pos]
  exact div_le_div_of_nonneg_right he scale_pos.le

private theorem twoZ_error : |Real.log 2 - (twoZ:ℝ)/(S:ℝ)| ≤ 4/10^150 := by
  have h := logZ_error 4 3 (by decide) (by decide) (by decide)
  have l := logZ_error 2 3 (by decide) (by decide) (by decide)
  simp only [Int.cast_ofNat] at h l
  have e : Real.log 2 = Real.log (4/3) - Real.log (2/3) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [e, twoZ, Int.cast_sub, sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h l).trans (by norm_num))

private theorem shift_eq (a k : ℤ) (ha : 0 < a) (hk : -3 ≤ k) :
    Real.log ((shiftA a k:ℝ) / ((8*D:ℤ):ℝ)) =
      Real.log ((a:ℝ)/D) + (k:ℝ)*Real.log 2 := by
  have ha' : 0 < (a:ℝ) := Int.cast_pos.mpr ha
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr (by decide +kernel)
  have eq : (shiftA a k:ℝ) / ((8*D:ℤ):ℝ) = (a:ℝ)/D * (2:ℝ)^k := by
    rw [shiftA, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k+3),
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
    ring
  rw [eq, Real.log_mul (div_pos ha' hd).ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]

private theorem anchorZ_error {a k : ℤ} (ha : 0 < a) (kl : -3 ≤ k) (ku : k ≤ 2)
    (hl : 2*(8*D) ≤ 3*shiftA a k) (hu : 3*shiftA a k ≤ 4*(8*D)) :
    |Real.log ((a:ℝ)/D) - (anchorZ a k:ℝ)/(S:ℝ)| ≤ 14/10^150 := by
  have ht := logZ_error (shiftA a k) (8*D) (by decide +kernel) hl hu
  have hk : |(k:ℝ)| ≤ 3 := by
    exact_mod_cast (show |k| ≤ 3 from abs_le.mpr ⟨kl, by omega⟩)
  have h2 := mul_le_mul hk twoZ_error (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h2
  have e : Real.log ((a:ℝ)/D) - (anchorZ a k:ℝ)/(S:ℝ) =
      (Real.log ((shiftA a k:ℝ) / ((8*D:ℤ):ℝ)) - (logZ (shiftA a k) (8*D):ℝ)/S) -
      (k:ℝ)*(Real.log 2 - (twoZ:ℝ)/S) := by
    rw [shift_eq a k ha kl, anchorZ, Int.cast_sub, Int.cast_mul]
    ring
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add ht h2).trans (by norm_num))

private theorem match_error (b g : ℤ) (h : (b-g).natAbs * 10^144 ≤ S.toNat) :
    |(b:ℝ)/S - (g:ℝ)/S| ≤ 1/10^144 := by
  have he : ((b-g).natAbs:ℤ) * 10^144 ≤ (S.toNat:ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by decide +kernel : 0 ≤ S), Int.natCast_natAbs] at he
  rw [div_sub_div_same, abs_div, abs_of_pos scale_pos,
    div_le_div_iff₀ scale_pos (by positivity), one_mul]
  exact_mod_cast he

/-- The integer anchor check controls the logarithm at the beginning of a panel. -/
theorem anchor {a g k : ℤ} (h : anchorOK a g k) :
    |Real.log ((a:ℝ)/(D:ℝ)) - (g:ℝ)/(S:ℝ)| ≤ 1/10^143 := by
  obtain ⟨ha, kl, ku, hl, hu, hg⟩ := h
  have h1 := anchorZ_error ha kl ku hl hu
  have h2 := match_error _ _ hg
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by norm_num))

end PieceCert

#print axioms PieceCert.anchor

import IntLemma

/-! A rational integral checker for signed power coefficients. Integer
division uses the lower quotient, including when a coefficient is negative.
The proof permits the stored list to have fewer terms than the stated cap. -/
namespace PieceCert
open Finset
set_option exponentiation.threshold 2048

private lemma scale_pos : 0 < (S:ℚ) := by norm_num [S]
private lemma unit_pos : 0 < (unit:ℚ) := by norm_num [unit]

private lemma c_head (a : ℤ) (c : List ℤ) :
    coeff (a :: c) 0 = (a:ℚ) / S := rfl
private lemma c_tail (a : ℤ) (c : List ℤ) (i : ℕ) :
    coeff (a :: c) (i+1) = coeff c i := rfl

private theorem abs_eq {n : ℕ} (c : List ℤ) (h : c.length ≤ n) :
    (∑ i ∈ range n, |coeff c i|) = (sizeZ c : ℚ) / S := by
  induction c generalizing n with
  | nil => simp [coeff,sizeZ]
  | cons a c ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : c.length ≤ n := by simpa using h
      rw [sum_range_succ']
      simp only [c_tail,c_head,ih h',abs_div,abs_of_pos scale_pos]
      have ez : sizeZ (a::c) = a.natAbs + sizeZ c := rfl
      rw [ez, Nat.cast_add, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      ring

private theorem eval_eq {n : ℕ} (c : List ℤ) (h : c.length ≤ n) (x : ℚ) :
    GridRule.poly n (coeff c) x = ev c x / (S:ℚ) := by
  unfold GridRule.poly
  induction c generalizing n with
  | nil => simp [coeff,ev]
  | cons a c ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : c.length ≤ n := by simpa using h
      rw [sum_range_succ']
      simp only [c_tail,c_head,pow_succ,pow_zero,mul_one,← mul_assoc,← sum_mul,ih h']
      have ee : ev (a::c) x = (a:ℚ) + x * ev c x := rfl
      rw [ee]
      ring

private lemma floor_error (a : ℤ) (k : ℕ) :
    |(a:ℚ) / S / (↑(k+1:ℕ):ℚ) - ((a / ((k:ℤ)+1) : ℤ):ℚ) / S| ≤ 1/(S:ℚ) := by
  have hp : 0 < ((k:ℤ)+1) := by omega
  have hp' : (0:ℚ) < ↑(k+1:ℕ) := by positivity
  have lower : ((a / ((k:ℤ)+1) : ℤ):ℚ) * (↑(k+1:ℕ):ℚ) ≤ (a:ℚ) := by
    exact_mod_cast Int.ediv_mul_le a hp.ne'
  have upper : (a:ℚ) < (((a / ((k:ℤ)+1) : ℤ):ℚ)+1) * (↑(k+1:ℕ):ℚ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hp
  rw [div_right_comm, ← sub_div, abs_div, abs_of_pos scale_pos]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp').mpr lower))]
  exact sub_le_iff_le_add'.mpr ((div_lt_iff₀ hp').mpr upper).le

private theorem acc_error {n : ℕ} (c : List ℤ) (h : c.length ≤ n) (k : ℕ) :
    |(∑ i ∈ range n, coeff c i / (↑(k+i+1:ℕ):ℚ)) - (integrate k c:ℚ)/S| ≤
      (c.length:ℚ)/S := by
  induction c generalizing n k with
  | nil => simp [coeff,integrate]
  | cons a c ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : c.length ≤ n := by simpa using h
      have es (i : ℕ) : k+(i+1)+1 = (k+1)+i+1 := by omega
      rw [sum_range_succ']
      simp only [c_tail,c_head,es,Nat.add_zero,integrate,Int.cast_add,List.length_cons]
      rw [show (↑(c.length+1:ℕ):ℚ) = (c.length:ℚ)+1 by simp]
      rw [add_div, add_comm (((a / ((k:ℤ)+1) : ℤ):ℚ)/S), ← sub_add_sub_comm, add_div]
      exact (abs_add_le _ _).trans (add_le_add (ih h' (k+1)) (floor_error a k))

private lemma target_error {w v : ℤ}
    (h : (w * unit - v*S).natAbs * 10^138 ≤ (unit*S).toNat) :
    |(w:ℚ)/S - (v:ℚ)/unit| ≤ 1/10^138 := by
  have hp : (0:ℤ) ≤ unit * S := by norm_num [unit,S]
  have hi : |w * unit - v*S| * (10:ℤ)^138 ≤ unit * S := by
    have H := Int.ofNat_le.mpr h
    rw [Int.toNat_of_nonneg hp, Nat.cast_mul, Int.natCast_natAbs] at H
    exact_mod_cast H
  have hq : |(w:ℚ)*unit - (v:ℚ)*S| * (10:ℚ)^138 ≤ (unit:ℚ)*S := by
    exact_mod_cast hi
  rw [div_sub_div _ _ scale_pos.ne' unit_pos.ne',abs_div,abs_of_pos (mul_pos scale_pos unit_pos)]
  rw [div_le_div_iff₀ (mul_pos scale_pos unit_pos) (by norm_num : (0:ℚ)<10^138),
    one_mul, mul_comm (S:ℚ) (v:ℚ), mul_comm (S:ℚ) (unit:ℚ)]
  exact hq

theorem integral_cert {c : List ℤ} {v : ℤ} (h : intOK c v) :
    (∑ i ∈ Finset.range 427, |coeff c i|) ≤ 10^10 ∧
    |GridRule.integralPoly 427 (coeff c) - (v:ℚ)/(unit:ℚ)| ≤ 1/10^137 ∧
    (∀ x : ℚ, GridRule.poly 427 (coeff c) x = ev c x / (S:ℚ)) := by
  obtain ⟨hl,hs,hm⟩ := h
  refine ⟨?_,?_,eval_eq c hl⟩
  · rw [abs_eq c hl,div_le_iff₀ scale_pos]
    exact_mod_cast hs
  · have err : |GridRule.integralPoly 427 (coeff c) - (integrate 0 c:ℚ)/S| ≤
        (c.length:ℚ)/S := by
      simpa only [GridRule.integralPoly,Nat.zero_add, Nat.cast_succ] using acc_error c hl 0
    apply (abs_sub_le _ ((integrate 0 c:ℚ)/S) _).trans
    apply (add_le_add err (target_error hm)).trans
    have hlen : (c.length:ℚ) ≤ 427 := by exact_mod_cast hl
    apply (add_le_add_left (div_le_div_of_nonneg_right hlen scale_pos.le) _).trans
    norm_num [S]

#check @integral_cert
#print axioms integral_cert
end PieceCert

import LocalTransfer
import LogContact

/-! Local sufficient test for the two logarithm terms. The polynomial
integral is the rational sum of powers divided by their exponents plus one.
No assumption about the average of a logarithm on the board is used. -/
namespace AlphaBoard.Pieces
open Finset GridRule
set_option exponentiation.threshold 2048

def LogModel (p : ℚ → ℚ) (d target : ℚ) : Prop :=
  ∃ (c : ℕ → ℚ) (P G P' G' : ℝ → ℝ),
    (∑ j ∈ range 427, |c j|) ≤ 10^10 ∧
    |integralPoly 427 c - target| ≤ 1/10^137 ∧
    (∀ x ∈ Set.Icc (0:ℚ) 1, P x = (p x:ℝ) ∧
      G x = ((poly 427 c x + d * p x:ℚ):ℝ)) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt P (P' x) x) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt G (G' x) x) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, 1/6 ≤ P x ∧ P x ≤ 6) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, |P x * G' x - P' x| ≤ 1/10^144) ∧
    |Real.log (P 0) - G 0| ≤ 1/10^143

theorem log_size (q : ℚ) (h : 1/6 ≤ q ∧ q ≤ 6) : |logSeries q| ≤ 6 := by
  have ha := (Rat.cast_le (K:=ℝ)).mpr h.1
  have hb := (Rat.cast_le (K:=ℝ)).mpr h.2
  norm_num at ha hb
  have hp : (0:ℝ) < q := by linarith
  have he := abs_le.mp (log_enclosed q h.1 h.2)
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/6) ha
  have loghi := Real.log_le_sub_one_of_pos hp
  have loglo := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at loglo
  norm_num [one_div] at hi
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_abs, Rat.cast_ofNat, abs_le]
  constructor <;> linarith only [loghi,loglo,hi,hb,he.1,he.2]

private theorem at_log {p a d b : ℚ} {P G : ℝ}
    (hp : P = (p:ℝ)) (hg : G = ((b+d*p:ℚ):ℝ))
    (hr : 1/6 ≤ P ∧ P ≤ 6) (he : |Real.log P - G| ≤ 1/10^142)
    (ha : a = logSeries p - d*p) : |a-b| ≤ 11/10^136 := by
  subst P G a
  have h₁ : 1/6 ≤ p := (Rat.cast_le (K:=ℝ)).mp (by norm_num; exact hr.1)
  have h₂ : p ≤ 6 := (Rat.cast_le (K:=ℝ)).mp (by norm_num; exact hr.2)
  have l := log_enclosed p h₁ h₂
  rw [sub_sub, add_comm (d*p)]
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_abs,Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
  apply le_trans (abs_sub_le _ (Real.log p) _)
  rw [abs_sub_comm _ (Real.log p)]
  exact (add_le_add l he).trans (by norm_num)

private theorem small_poly {c : ℕ → ℚ} (hc : (∑ j ∈ range 427, |c j|) ≤ 10^10)
    {x : ℚ} (hx : x ∈ Set.Icc (0:ℚ) 1) : |poly 427 c x| ≤ 10^10 := by
  unfold poly
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ hc
  apply sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

theorem log_match {m : ℕ} (hm : 0 < m) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    {f : Fin m → ℚ} {p : ℚ → ℚ} {d target : ℚ} (h : LogModel p d target)
    (bound : ∀ i, |f i| ≤ 12)
    (ident : ∀ i : Fin m, i.val+1 < m →
      f i = logSeries (p (((i.val:ℚ)+t)/m)) - d*p (((i.val:ℚ)+t)/m)) :
    Match t f target := by
  obtain ⟨c,P,G,P',G',cs,integral,link,dp,dg,pr,res,initial⟩ := h
  let k : Fin m := ⟨m-1, by omega⟩
  refine ⟨c,k,cs.trans (by norm_num),?_,?_⟩
  · intro i
    let x := ((i.val:ℚ)+t)/m
    have mp : (0:ℚ) < m := Nat.cast_pos.mpr hm
    have hx : x ∈ Set.Icc (0:ℚ) 1 := by
      refine ⟨by dsimp [x]; positivity, (div_le_one mp).mpr ?_⟩
      exact le_trans (add_le_add_right hu _) (by exact_mod_cast i.isLt)
    by_cases hic : i = k
    · rw [ite_eq_left hic]
      exact (abs_sub _ _).trans ((add_le_add (bound i) (small_poly cs hx)).trans (by norm_num))
    · rw [ite_eq_right hic, add_zero]
      have hxr : (x:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
      have hi : i.val+1 < m := by
        by_contra hb
        exact hic (Fin.ext (by dsimp [k]; omega))
      exact at_log (link x hx).1 (link x hx).2 (pr _ hxr)
        (log_contact P G P' G' dp dg (fun z hz => (pr z hz).1) res initial hxr)
        (ident i hi)
  · apply (abs_sub_le _ (integralPoly 427 c) _).trans
    have e := (outer_bound c).trans (mul_le_mul_of_nonneg_right cs (by positivity))
    exact (add_le_add e integral).trans (by decide +kernel)

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.log_match

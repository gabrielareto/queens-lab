import Rule

/-! A checked rule approximates each monomial in its range. Truncation costs
at most one integer unit per unit of raw weight. -/

namespace GridRule
set_option exponentiation.threshold 600

private lemma scale_positive : 0 < L := by
  unfold L
  exact pow_pos (by decide) _

private lemma power_enclosure (x j : ℕ) :
    (trunc x j:ℚ) ≤ ((x:ℚ)/L)^j * L ∧
    ((x:ℚ)/L)^j * L ≤ (trunc x j:ℚ) + 1 := by
  have ht : trunc x j = x^j * L / L^j := by
    rw [trunc, Nat.shiftRight_eq_div_pow, pow_mul, L]
  have hl : trunc x j * L^j ≤ x^j * L := by
    rw [ht]
    exact Nat.div_mul_le_self _ _
  have hu : x^j * L ≤ (trunc x j + 1) * L ^ j := by
    apply Nat.le_of_lt
    rw [ht, ← Nat.div_lt_iff_lt_mul (pow_pos scale_positive _)]
    exact Nat.lt_succ_self _
  have p : 0 < (L:ℚ) := by exact_mod_cast scale_positive
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos p _), div_le_iff₀ (pow_pos p _)]
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

private def totalWeight (r : Nodes) : ℕ :=
  r.foldr (fun p t => p.2 + t) 0

private lemma raw_enclosure (r : Nodes) (j : ℕ) :
    (raw r j:ℚ) ≤ average r (fun x => x^j) * L * L ∧
    average r (fun x => x^j) * L * L ≤ (raw r j:ℚ) + totalWeight r := by
  induction r with
  | nil =>
    change ((0:ℕ):ℚ) ≤ (0:ℚ)*L*L ∧ (0:ℚ)*L*L ≤ ((0:ℕ):ℚ)+((0:ℕ):ℚ)
    simp only [Nat.cast_zero, zero_mul, zero_add, le_rfl, and_self]
  | cons p r ih =>
    have hp : 0 < (L:ℚ) := by exact_mod_cast scale_positive
    have hw : 0 ≤ (p.2:ℚ) := by positivity
    obtain ⟨hl,hu⟩ := power_enclosure p.1 j
    have step :
        average (p :: r) (fun x => x^j) * L * L =
        p.2 * (((p.1:ℚ)/L)^j * L) + average r (fun x => x^j) * L * L := by
      change ((p.2:ℚ)/L * ((p.1:ℚ)/L)^j + average r (fun x => x^j)) * L * L = _
      rw [add_mul, add_mul, mul_right_comm ((p.2:ℚ)/L), div_mul_cancel₀ _ hp.ne', mul_assoc]
    have hr : raw (p :: r) j = p.2 * trunc p.1 j + raw r j := rfl
    have hw' : totalWeight (p :: r) = p.2 + totalWeight r := rfl
    rw [step, hr, hw', Nat.cast_add, Nat.cast_mul, Nat.cast_add]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left hl hw) ih.1
    · exact (add_le_add (mul_le_mul_of_nonneg_left hu hw) ih.2).trans (by ring_nf; exact le_rfl)

private theorem normalize_error {x v w b d : ℚ}
    (hb : 0 < b) (hd : 0 < d) (hw : w < 2*b)
    (lo : v ≤ x*b*b) (hi : x*b*b ≤ v+w)
    (check₁ : v*d ≤ b*b+256*b*d) (check₂ : b*b ≤ v*d+256*b*d) :
    |x - 1/d| ≤ 258/b := by
  have h₁ := mul_le_mul_of_nonneg_right lo hd.le
  have h₂ := mul_le_mul_of_nonneg_right hi hd.le
  have h₃ := mul_le_mul_of_nonneg_right hw.le hd.le
  have h₄ := mul_pos hb hd
  rw [abs_le]
  constructor <;> field_simp <;>
    apply (mul_le_mul_iff_right₀ hb).mp <;>
    linarith only [h₁, h₂, h₃, h₄, check₁, check₂]

theorem moment_error {r : Nodes} {j : ℕ} (hs : shape r = true) (hc : check r j = true) :
    |average r (fun x => x^j) - 1/((j:ℚ)+1)| ≤ 258/(L:ℚ) := by
  have c : raw r j * (j+1) ≤ L*L+256*L*(j+1) ∧
      L*L ≤ raw r j*(j+1) + 256*L*(j+1) := of_decide_eq_true hc
  rw [shape, Bool.and_eq_true] at hs
  have w : totalWeight r < 2*L := of_decide_eq_true hs.2
  obtain ⟨lo,hi⟩ := raw_enclosure r j
  refine normalize_error (by exact_mod_cast scale_positive) (by positivity) ?_ lo hi ?_ ?_
  · exact_mod_cast w
  · exact_mod_cast c.1
  · exact_mod_cast c.2

end GridRule
#print axioms GridRule.moment_error

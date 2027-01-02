import Target
namespace AlphaBoard

/-- All input coefficients are integers over 2^320. -/
def scale : ℕ := 2^320

def horner (p : List ℤ) (x : ℚ) : ℚ :=
  p.foldr (fun a z => (a:ℚ) + x*z) 0

def mass (p : List ℤ) : ℕ := p.foldr (fun a z => a.natAbs + z) 0

def okRow (L : ℕ) (p : List ℤ) : Bool :=
  match p with
  | [] => false
  | a :: xs =>
    decide ((L:ℤ)*scale ≤ 10000*(a-(mass xs:ℤ)) ∧
      a+(mass xs:ℤ) ≤ 6*(scale:ℤ))

theorem horner_abs (p : List ℤ) (x : ℚ) (hx : |x| ≤ 1) :
    |horner p x| ≤ (mass p:ℚ) := by
  induction p with
  | nil => simp [horner,mass]
  | cons a xs ih =>
    change |(a:ℚ) + x*horner xs x| ≤ ((a.natAbs + mass xs:ℕ):ℚ)
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
      ((one_mul _).le.trans ih))

theorem certified_row (L : ℕ) (p : List ℤ) (h : okRow L p = true)
    (x : ℚ) (hx : |x| ≤ 1) :
    L/10000 ≤ horner p x / (scale:ℚ) ∧ horner p x / (scale:ℚ) ≤ 6 := by
  cases p with
  | nil => simp [okRow] at h
  | cons a xs =>
    simp only [okRow,decide_eq_true_eq] at h
    obtain ⟨hl,hu⟩ := h
    have low : (L:ℚ)*scale ≤ 10000*((a:ℚ)-mass xs) := by exact_mod_cast hl
    have high : (a:ℚ) + mass xs ≤ 6*scale := by exact_mod_cast hu
    have hh := abs_le.mp ((abs_mul x (horner xs x)).le.trans
      ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
        ((one_mul _).le.trans (horner_abs xs x hx))))
    have hs : (0:ℚ) < scale := by unfold scale; positivity
    change (L:ℚ)/10000 ≤ ((a:ℚ) + x*horner xs x) / scale ∧
      ((a:ℚ) + x*horner xs x) / scale ≤ 6
    rw [le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> linarith only [low,high,hh.1,hh.2]

def stored (rows : List (List ℤ)) (x : ℚ) : ℚ :=
  let t := (rows.length : ℚ)*x
  let j := min ⌊t⌋₊ (rows.length-1)
  horner (rows[j]?.getD []) (t-j) / scale

end AlphaBoard

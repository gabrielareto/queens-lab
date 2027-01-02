import Board

/-! Exact rational tests on a pair of finite diagonal families and the two
axial families. Taking logarithms is confined to the comparison with the
real optimization problem. The tests themselves are computable. -/
namespace AlphaBoard
open Real Finset QD.Queens QD.Queens.StartFit
variable {n : ℕ}

def qcell (q : Label n → ℚ) (i j : Fin n) : ℚ :=
  q (rowTag i) * q (colTag j) * q (.inr (.inl (diff (i,j)))) *
    q (.inr (.inr (QD.Queens.plus (i,j)))) / n

def qvac (q : Label n → ℚ) (l : Diag n) : ℚ := q (.inr l)

def qproject (u : Fin n → Fin n → ℚ) (l : Diag n) : ℚ :=
  ∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then u i j else 0

def qrowErr (q : Label n → ℚ) (i : Fin n) : ℚ := (∑ j, qcell q i j) - 1
def qcolErr (q : Label n → ℚ) (j : Fin n) : ℚ := (∑ i, qcell q i j) - 1
def qdiagErr (q : Label n → ℚ) (l : Diag n) : ℚ :=
  qvac q l + qproject (qcell q) l - 1

def GoodFactors (q : Label n → ℚ) : Prop := ∀ l, (1:ℚ)/6 ≤ q l ∧ q l ≤ 6

instance (q : Label n → ℚ) : Decidable (GoodFactors q) := by
  unfold GoodFactors
  infer_instance

def QTests (q : Label n → ℚ) : Prop :=
  (∑ i, (qrowErr q i)^2) ≤ (n:ℚ)/10^130 ∧
  (∑ j, (qcolErr q j)^2) ≤ (n:ℚ)/10^130 ∧
  (∑ l, (qdiagErr q l)^2) ≤ (n:ℚ)/10^134 ∧
  (∀ i, |qrowErr q i| ≤ 1/100000) ∧
  (∀ j, |qcolErr q j| ≤ 1/100000) ∧
  (∀ l, |qdiagErr q l| ≤ 1/100000) ∧
  (∀ i j, 771/10000 ≤ n * qcell q i j) ∧
  (∀ l, 1731/10000 ≤ qvac q l)

instance (q : Label n → ℚ) : Decidable (QTests q) := by
  unfold QTests
  infer_instance

noncomputable def logged (q : Label n → ℚ) (l : Label n) : ℝ := Real.log (q l : ℝ)

theorem factor_pos {q : Label n → ℚ} (hq : GoodFactors q) (l : Label n) : 0 < (q l : ℝ) :=
  Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1 / 6) (hq l).1)

theorem cast_cell {q : Label n → ℚ} (hq : GoodFactors q) (i j : Fin n) :
    (qcell q i j : ℝ) = cell (logged q) i j := by
  simp only [qcell, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, cell, prices, along_xy,
    Real.exp_add, logged, Real.exp_log (factor_pos hq _)]

theorem cast_vac {q : Label n → ℚ} (hq : GoodFactors q) (l : Diag n) :
    (q (.inr l) : ℝ) = vac (logged q) l :=
  (Real.exp_log (factor_pos hq _)).symm

theorem cast_qproject {q : Label n → ℚ} (hq : GoodFactors q) (l : Diag n) :
    (qproject (qcell q) l : ℝ) = project (cell (logged q)) l := by
  simp only [qproject, project, Rat.cast_sum, apply_ite (fun x : ℚ => (x : ℝ)),
    Rat.cast_zero, cast_cell hq]

theorem cast_rowErr {q : Label n → ℚ} (hq : GoodFactors q) (i : Fin n) :
    (qrowErr q i : ℝ) = rowErr (logged q) i := by
  simp only [qrowErr, rowErr, Rat.cast_sub, Rat.cast_sum, Rat.cast_one, cast_cell hq]

theorem cast_colErr {q : Label n → ℚ} (hq : GoodFactors q) (j : Fin n) :
    (qcolErr q j : ℝ) = colErr (logged q) j := by
  simp only [qcolErr, colErr, Rat.cast_sub, Rat.cast_sum, Rat.cast_one, cast_cell hq]

theorem cast_diagErr {q : Label n → ℚ} (hq : GoodFactors q) (l : Diag n) :
    (qdiagErr q l : ℝ) = diagErr (logged q) l := by
  simp only [qdiagErr, diagErr, qvac, Rat.cast_add, Rat.cast_sub, Rat.cast_one,
    cast_vac hq, cast_qproject hq]

theorem cast_tests {q : Label n → ℚ} (hq : GoodFactors q) (ht : QTests q) :
    Tests (logged q) := by
  obtain ⟨r2,c2,p2,r,c,p,a,b⟩ := ht
  constructor
  · simpa only [Rat.cast_sum, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, cast_rowErr hq] using (Rat.cast_le (K := ℝ)).mpr r2
  · simpa only [Rat.cast_sum, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, cast_colErr hq] using (Rat.cast_le (K := ℝ)).mpr c2
  · simpa only [Rat.cast_sum, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, cast_diagErr hq] using (Rat.cast_le (K := ℝ)).mpr p2
  · intro i
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, cast_rowErr hq]
      using (Rat.cast_le (K := ℝ)).mpr (r i)
  · intro j
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, cast_colErr hq]
      using (Rat.cast_le (K := ℝ)).mpr (c j)
  · intro l
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, cast_diagErr hq]
      using (Rat.cast_le (K := ℝ)).mpr (p l)
  · intro i j
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_mul, cast_cell hq]
      using (Rat.cast_le (K := ℝ)).mpr (a i j)
  · intro l
    simpa only [qvac, Rat.cast_div, Rat.cast_ofNat, cast_vac hq]
      using (Rat.cast_le (K := ℝ)).mpr (b l)

#print axioms cast_cell
#print axioms cast_vac
#print axioms cast_tests
end AlphaBoard

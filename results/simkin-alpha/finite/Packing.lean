import IntLemma

/-! Recover polynomial identities from one integer evaluation and coefficient bounds. -/
namespace PieceCert

theorem ev_cons {K : Type} [Ring K] (a : ℤ) (p : List ℤ) (x : K) :
    ev (a :: p) x = (a : K) + x * ev p x := rfl

theorem ev_nil {K : Type} [Ring K] (x : K) : ev [] x = 0 := rfl

theorem size_cons (a : ℤ) (p : List ℤ) : sizeZ (a :: p) = a.natAbs + sizeZ p := rfl

theorem size_nil : sizeZ [] = 0 := rfl

theorem ev_int (p : List ℤ) (x : ℤ) : ev p x = evalZ p x := by
  induction p with
  | nil => rfl
  | cons a xs ih =>
    rw [ev_cons, Int.cast_id, ih]
    rfl

theorem ev_add {K : Type} [Ring K] (p q : List ℤ) (x : K) :
    ev (plusZ p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => rw [plusZ, ev_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil =>
      rw [ev_nil, add_zero]
      rfl
    | cons b q =>
      rw [plusZ, ev_cons, Int.cast_add, ih, ev_cons, ev_cons, mul_add, add_add_add_comm]

theorem ev_times {K : Type} [Ring K] (k : ℤ) (p : List ℤ) (x : K) :
    ev (timesZ k p) x = (k : K) * ev p x := by
  induction p with
  | nil =>
    change (0 : K) = (k : K) * 0
    exact (mul_zero _).symm
  | cons a p ih =>
    change ((↑(k*a) : K) + x * ev (timesZ k p) x) = _
    rw [ev_cons, ih, Int.cast_mul, mul_add, (Int.commute_cast x k).left_comm]

theorem size_add (p q : List ℤ) : sizeZ (plusZ p q) ≤ sizeZ p + sizeZ q := by
  induction p generalizing q with
  | nil => rw [plusZ, size_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil =>
      rw [size_nil, add_zero]
      exact le_rfl
    | cons b q =>
      rw [plusZ, size_cons, size_cons, size_cons]
      exact (Nat.add_le_add (Int.natAbs_add_le a b) (ih q)).trans (by omega)

theorem size_times (k : ℤ) (p : List ℤ) :
    sizeZ (timesZ k p) = k.natAbs * sizeZ p := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons a p ih =>
    change (k*a).natAbs + sizeZ (timesZ k p) = _
    rw [Int.natAbs_mul, ih, size_cons, mul_add]

/-- Auxiliary convolution, absent from the certificate checker. -/
def convZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => plusZ (timesZ a q) (0 :: convZ p q)

theorem ev_conv {K : Type} [Ring K] (p q : List ℤ) (x : K) :
    ev (convZ p q) x = ev p x * ev q x := by
  induction p with
  | nil => rw [convZ, ev_nil, zero_mul]
  | cons a p ih =>
    rw [convZ, ev_add, ev_times, ev_cons, Int.cast_zero, zero_add, ih, ev_cons, add_mul, mul_assoc]

theorem size_conv (p q : List ℤ) : sizeZ (convZ p q) ≤ sizeZ p * sizeZ q := by
  induction p with
  | nil => rw [convZ, size_nil, zero_mul]
  | cons a p ih =>
    rw [convZ]
    apply (size_add _ _).trans
    rw [size_times, size_cons, Int.natAbs_zero, zero_add, size_cons, add_mul]
    exact Nat.add_le_add le_rfl ih

/-- A zero evaluation at a base exceeding the coefficient 1-norm
forces each (signed) coefficient to vanish, starting at the constant term. -/
theorem packed_zero {K : Type} [Ring K] {p : List ℤ} {base : ℤ}
    (he : evalZ p base = 0) (hb : (sizeZ p : ℤ) < base) (x : K) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a + base * evalZ p base = 0 at he
    rw [size_cons, Nat.cast_add] at hb
    have hp : (0 : ℤ) < base := by omega
    have had : base ∣ a := ⟨-evalZ p base, by rw [mul_neg]; linarith only [he]⟩
    have ha : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs had (by omega)
    rw [ha, zero_add] at he
    have ht := (Int.mul_eq_zero.mp he).resolve_left hp.ne'
    rw [ev_cons, ha, Int.cast_zero, ih ht (by omega), mul_zero, add_zero]

theorem packed_eq {K : Type} [Ring K] {p q : List ℤ} {base : ℤ}
    (he : evalZ p base = evalZ q base) (hb : (sizeZ p : ℤ) + sizeZ q < base)
    (x : K) : ev p x = ev q x := by
  have hp : evalZ (plusZ p (timesZ (-1) q)) base = 0 := by
    rw [← ev_int, ev_add, ev_times, ev_int, ev_int, Int.cast_id, neg_one_mul, he, add_neg_cancel]
  have hsize := size_add p (timesZ (-1) q)
  rw [size_times, Int.natAbs_neg, Int.natAbs_one, one_mul] at hsize
  have h := packed_zero hp (by omega) x
  rw [ev_add, ev_times, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem residual_packed {p g r : List ℤ}
    (he : evalZ p B * evalZ (diffZ g) B - S * evalZ (diffZ p) B = evalZ r B)
    (hb : (sizeZ p : ℤ) * sizeZ (diffZ g) + S * sizeZ (diffZ p) + sizeZ r < B)
    (x : ℝ) : ev p x * ev (diffZ g) x - (S : ℝ) * ev (diffZ p) x = ev r x := by
  have hc : evalZ (convZ p (diffZ g)) B = evalZ (plusZ r (timesZ S (diffZ p))) B := by
    rw [← ev_int, ← ev_int, ev_conv, ev_add, ev_times, Int.cast_id, ev_int, ev_int, ev_int, ev_int]
    exact sub_eq_iff_eq_add.mp he
  have sz1 : (sizeZ (convZ p (diffZ g)) : ℤ) ≤ (sizeZ p : ℤ) * sizeZ (diffZ g) := by
    exact_mod_cast size_conv p (diffZ g)
  have sz2 : (sizeZ (plusZ r (timesZ S (diffZ p))) : ℤ) ≤ (sizeZ r : ℤ) + S * sizeZ (diffZ p) := by
    have hab := size_add r (timesZ S (diffZ p))
    rw [size_times] at hab
    have hcast := (Nat.cast_le (α := ℤ)).mpr hab
    rw [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg (by unfold S; positivity : (0 : ℤ) ≤ S)] at hcast
    exact hcast
  have h := packed_eq hc (by linarith only [sz1, sz2, hb]) x
  rw [ev_conv, ev_add, ev_times] at h
  exact sub_eq_iff_eq_add.mpr h

end PieceCert

#print axioms PieceCert.ev_add
#print axioms PieceCert.ev_times
#print axioms PieceCert.packed_zero
#print axioms PieceCert.packed_eq
#print axioms PieceCert.residual_packed

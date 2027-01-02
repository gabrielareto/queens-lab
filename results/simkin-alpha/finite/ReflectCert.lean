import Elementary
import Packing

namespace PieceCert
set_option exponentiation.threshold 2048
def flipZ : List ℤ → List ℤ
  | [] => []
  | a :: xs =>
    let q := flipZ xs
    plusZ [a] (plusZ q (0 :: timesZ (-1) q))

theorem ev_flip {K : Type} [CommRing K] (a : List ℤ) (x : K) :
    ev (flipZ a) x = ev a (1-x) := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    rw [flipZ, ev_add, ev_add, ev_cons, ev_cons, ev_cons, ev_times,
      ev_nil, Int.cast_zero, Int.cast_neg, Int.cast_one, ih]
    ring

theorem flip_size (a : List ℤ) : sizeZ (flipZ a) ≤ weight2 a := by
  induction a with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [flipZ]
    apply le_trans (size_add _ _)
    apply le_trans (Nat.add_le_add_left (size_add _ _) _)
    rw [size_cons, size_nil, size_cons, size_times, Int.natAbs_neg,
      Int.natAbs_one, Int.natAbs_zero, one_mul, add_zero, zero_add]
    change y.natAbs + _ ≤ y.natAbs + 2 * weight2 ys
    omega

theorem input {a p : List ℤ} {b : Bool} (h : sourceOK a p b) (x : ℚ) :
    ev p x = AlphaBoard.horner a (if b then 1-x else x) := by
  cases b with
  | false =>
    have H : a = p := h
    subst p
    rfl
  | true =>
    have H : evalZ p B = evalZ a (1-B) ∧ (sizeZ p:ℤ)+weight2 a < B := h
    have e : evalZ p B = evalZ (flipZ a) B := by
      rw [← ev_int (flipZ a), ev_flip, ev_int]
      exact H.1
    have z := flip_size a
    have sz := H.2
    rw [packed_eq e (by omega) x, ev_flip]
    rfl

theorem g_value (p c : List ℤ) (d : ℤ) (x : ℚ) :
    ev (makeG p c d) x / (S:ℚ) =
    ev c x / (S:ℚ) + (d:ℚ)*(ev p x / (D:ℚ)) := by
  rw [makeG,ev_add,ev_times,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Zscale]
  have h : (D:ℚ) ≠ 0 := by norm_num [D]
  field_simp
end PieceCert
#print axioms PieceCert.input

import LocalTransfer

/-! Exact folding of the physical index into the piece and its local coordinate.
Axis grids use midpoints, diagonal grids right endpoints. A right endpoint at a
seam must be handled separately and is deliberately excluded from slant_index. -/
namespace AlphaBoard.Pieces
open QD.Queens
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def which {b : ℕ} (j : Fin (2*b)) :=
  if j.val < b then b-1-j.val else j.val-b

def arg {b m : ℕ} (j : Fin (2*b)) (i : Fin m) (t : ℚ) : ℚ :=
  let x := ((i.val:ℚ)+t)/m
  if j.val < b then 1-x else x

def pieceVal (p : List (List ℤ)) (k : ℕ) (u : ℚ) :=
  horner (p[k]?.getD []) u / (scale:ℚ)

variable {n b m : ℕ}

theorem which_lt (j : Fin (2*b)) : which j < b := by
  unfold which
  split <;> omega

private theorem grid_val {k : ℕ} (e : k*m=n) (j : Fin k) (i : Fin m) :
    (decom e (j,i)).val = i.val + m*j.val := by
  change (Fin.cast e (finProdFinEquiv (j,i))).val = _
  rw [Fin.val_cast, finProdFinEquiv_apply_val]

private theorem gap_cast (x y : ℕ) :
    (gapNat x y : ℚ) = |(x:ℚ)-y| := by
  unfold gapNat
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private theorem folded_value {p : List (List ℤ)} (hp : p.length = b)
    (j : Fin (2*b)) (i : Fin m) (t z : ℚ)
    (hl : 0 < (i.val:ℚ)+t) (hu : (i.val:ℚ)+t < m)
    (he : (b:ℚ)*z = |(j.val:ℚ) + ((i.val:ℚ)+t)/m - b|) :
    stored p z = pieceVal p (which j) (arg j i t) := by
  have hm : (0:ℚ) < m := hl.trans hu
  have h₀ : 0 < ((i.val:ℚ)+t)/m := div_pos hl hm
  have h₁ : ((i.val:ℚ)+t)/m < 1 := (div_lt_one hm).mpr hu
  have f : (b:ℚ)*z = (which j:ℚ) + arg j i t ∧
      0 ≤ arg j i t ∧ arg j i t < 1 := by
    rw [he]
    simp only [which, arg]
    split_ifs with hj
    · have hq : (j.val:ℚ)+1 ≤ b := by
        exact_mod_cast (show j.val + 1 ≤ b from hj)
      rw [abs_of_nonpos (by linarith only [hq,h₁]),
        Nat.cast_sub (show j.val ≤ b-1 by omega), Nat.cast_pred (by omega)]
      exact ⟨by ring, by linarith only [h₁], by linarith only [h₀]⟩
    · have hq : (b:ℚ) ≤ j.val := Nat.cast_le.mpr (le_of_not_gt hj)
      rw [abs_of_nonneg (by linarith only [hq,h₀]), Nat.cast_sub (le_of_not_gt hj)]
      exact ⟨by ring, h₀.le, h₁⟩
  have fl : ⌊(b:ℚ)*z⌋₊ = which j := by
    rw [f.1, add_comm, Nat.floor_add_natCast f.2.1]
    have h : ⌊arg j i t⌋₊ = 0 :=
      (Nat.floor_eq_iff f.2.1).mpr (by simpa using f.2)
    rw [h, zero_add]
  have mn : min (which j) (b-1) = which j :=
    min_eq_left (Nat.le_sub_one_of_lt (which_lt j))
  unfold stored
  simp only [hp, fl, mn, show (b:ℚ)*z-(which j:ℚ) = arg j i t by rw [f.1]; ring,
    pieceVal]

private theorem axis_eq (e : 2*b*m=n) (j : Fin (2*b)) (i : Fin m) :
    (b:ℚ) * axisArg (decom e (j,i)) = |(j.val:ℚ) + ((i.val:ℚ)+1/2)/m - b| := by
  have hb : (0:ℚ) < b := Nat.cast_pos.mpr (by have := j.isLt; omega)
  have hm : (0:ℚ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have en : (n:ℚ) = 2*(b:ℚ)*m := by exact_mod_cast e.symm
  have hn : (0:ℚ) < n := by rw [en]; positivity
  rw [axisArg, gap_cast, grid_val, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  rw [← abs_of_pos hb, ← abs_of_pos hn, ← abs_div, ← abs_mul, abs_of_pos hn, abs_of_pos hb]
  congr 1
  rw [en]
  field_simp
  ring

private theorem slant_eq (e : 2*b*m=2*n) (j : Fin (2*b)) (i : Fin m)
    (hk : (decom e (j,i)).val < 2*n-1) :
    (b:ℚ) * slantArg (n:=n) ⟨(decom e (j,i)).val,hk⟩ =
      |(j.val:ℚ) + ((i.val:ℚ)+1)/m - b| := by
  have hb : (0:ℚ) < b := Nat.cast_pos.mpr (by have := j.isLt; omega)
  have hm : (0:ℚ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have en : (n:ℚ) = (b:ℚ)*m := by
    have e' : n = b*m := by rw [mul_assoc] at e; omega
    exact_mod_cast e'
  have hn : (0:ℚ) < n := by rw [en]; positivity
  rw [slantArg, gap_cast]
  dsimp only
  rw [grid_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pred (by omega : 0 < n)]
  rw [← abs_of_pos hb, ← abs_of_pos hn, ← abs_div, ← abs_mul, abs_of_pos hn, abs_of_pos hb]
  congr 1
  rw [en]
  field_simp
  ring

private theorem slant_lt (e : 2*b*m=2*n) (j : Fin (2*b)) (i : Fin m) (h : i.val+1 < m) :
    (decom e (j,i)).val < 2*n-1 := by
  rw [grid_val]
  have h₁ : m*j.val + m ≤ 2*n := by
    rw [← e, ← Nat.mul_succ, mul_comm (2*b)]
    exact Nat.mul_le_mul_left m j.isLt
  omega

theorem axis_index (j : Fin (2*64)) (i : Fin (2^1017)) :
    axialLog trial (decom axisCount (j,i)) =
      logSeries (pieceVal axialData (which j) (arg j i (1/2))) := by
  have up : (i.val:ℚ)+1 ≤ ((2^1017:ℕ):ℚ) := by
    exact_mod_cast (show i.val+1 ≤ 2^1017 from i.isLt)
  exact congrArg logSeries (folded_value axialData_bounds.1 j i (1/2) _
    (by positivity) (lt_of_lt_of_le (add_lt_add_right (by norm_num : (1:ℚ)/2 < 1) _) up) (axis_eq axisCount j i))

theorem slant_index (j : Fin (2*128)) (i : Fin (2^1017)) (h : i.val+1 < 2^1017) :
    padded (n:=side) (diagLog trial) (decom slantCount (j,i)) =
      logSeries (pieceVal slantData (which j) (arg j i 1)) -
        pieceVal slantData (which j) (arg j i 1) := by
  have hk := slant_lt slantCount j i h
  have up : (i.val:ℚ)+1 < ((2^1017:ℕ):ℚ) := by exact_mod_cast h
  rw [padded, dite_eq_left hk]
  exact congrArg (fun q => logSeries q - q) (folded_value slantData_bounds.1 j i 1 _
    (by positivity) up (slant_eq slantCount j i hk))

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.axis_index
#print axioms AlphaBoard.Pieces.slant_index

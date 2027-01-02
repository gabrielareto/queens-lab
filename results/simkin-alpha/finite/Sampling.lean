import Factor
import RationalBoard

namespace AlphaBoard
open QD.Queens QD.Queens.StartFit
theorem stored_range {L : ℕ} {p : List (List ℤ)} (h : 0 < p.length)
    (ht : p.all (okRow L) = true) {x : ℚ} (hl : 0 ≤ x) (hu : x < 1) :
    L/10000 ≤ stored p x ∧ stored p x ≤ 6 := by
  let t := (p.length:ℚ)*x
  have hp : (0:ℚ) < p.length := by exact_mod_cast h
  have ht0 : 0 ≤ t := mul_nonneg hp.le hl
  have htl : t < p.length := by simpa [t] using mul_lt_mul_of_pos_left hu hp
  have hj : ⌊t⌋₊ < p.length := by
    exact_mod_cast ((Nat.floor_le ht0).trans_lt htl)
  have he : min ⌊t⌋₊ (p.length-1) = ⌊t⌋₊ := min_eq_left (by omega)
  have hu' := Nat.lt_floor_add_one t
  have hx : |t-(⌊t⌋₊:ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0))]
    linarith
  have ha := List.all_eq_true.mp ht _ (List.getElem_mem hj)
  unfold stored
  simp only [← show t = (p.length:ℚ)*x from rfl, he, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact certified_row L _ ha _ hx

variable {n : ℕ}
def gapNat (i j : ℕ) := (i-j)+(j-i)

/-- Twice the absolute midpoint coordinate, folded onto the unit interval. -/
def axisArg (i : Fin n) : ℚ :=
  (gapNat (2*i.val+1) n : ℚ) / n
def slantArg (k : Fin (2*n-1)) : ℚ :=
  (gapNat k.val (n-1) : ℚ) / n

theorem axis_range (i : Fin n) : 0 ≤ axisArg i ∧ axisArg i < 1 := by
  have hi := i.isLt
  have p : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  unfold axisArg
  constructor
  · positivity
  · rw [div_lt_one p]
    exact_mod_cast (show gapNat (2*i.val+1) n < n by unfold gapNat; omega)

theorem slant_range (k : Fin (2*n-1)) : 0 ≤ slantArg k ∧ slantArg k < 1 := by
  have hk := k.isLt
  have p : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  unfold slantArg
  constructor
  · positivity
  · rw [div_lt_one p]
    exact_mod_cast (show gapNat k.val (n-1) < n by unfold gapNat; omega)

def sample (a b : List (List ℤ)) : Label n → ℚ
  | .inl (.inl i) => stored a (axisArg i)
  | .inl (.inr i) => stored a (axisArg i)
  | .inr (.inl k) => stored b (slantArg (n:=n) k)
  | .inr (.inr k) => stored b (slantArg (n:=n) k)

structure Bands (a b : List (List ℤ)) : Prop where
  ax : a.length = 64 ∧ a.all (okRow 16019) = true
  dg : b.length = 128 ∧ b.all (okRow 1734) = true

variable {a b : List (List ℤ)}

lemma ax_bound (h : Bands a b) (i : Fin n) :
    16019/10000 ≤ stored a (axisArg i) ∧ stored a (axisArg i) ≤ 6 :=
  stored_range (by rw [h.ax.1]; decide) h.ax.2 (axis_range i).1 (axis_range i).2

lemma dg_bound (h : Bands a b) (l : Diag n) :
    1734/10000 ≤ sample (n:=n) a b (.inr l) ∧ sample (n:=n) a b (.inr l) ≤ 6 := by
  have v (k : Fin (2*n-1)) := stored_range (L:=1734) (p:=b)
    (by rw [h.dg.1]; decide) h.dg.2 (slant_range (n:=n) k).1 (slant_range (n:=n) k).2
  rcases l with k|k <;> exact v k

theorem good_sample (h : Bands a b) : GoodFactors (sample (n:=n) a b) := by
  rintro ((i|i)|l)
  · exact ⟨le_trans (by norm_num : (1:ℚ)/6 ≤ 16019/10000) (ax_bound h i).1,(ax_bound h i).2⟩
  · exact ⟨le_trans (by norm_num : (1:ℚ)/6 ≤ 16019/10000) (ax_bound h i).1,(ax_bound h i).2⟩
  · exact ⟨le_trans (by norm_num : (1:ℚ)/6 ≤ 1734/10000) (dg_bound (n:=n) h l).1,
      (dg_bound (n:=n) h l).2⟩

theorem lower_sample_cell (h : Bands a b) (i j : Fin n) :
    771/10000 ≤ n * qcell (sample (n:=n) a b) i j := by
  have hn : (0:ℚ)<n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  unfold qcell
  rw [mul_div_cancel₀ _ hn.ne']
  have hi : 16019/10000 ≤ sample (n:=n) a b (rowTag i) := (ax_bound h i).1
  have hj : 16019/10000 ≤ sample (n:=n) a b (colTag j) := (ax_bound h j).1
  have hd := (dg_bound (n:=n) h (.inl (diff (i,j)))).1
  have hs := (dg_bound (n:=n) h (.inr (QD.Queens.plus (i,j)))).1
  apply le_trans (by norm_num :
    (771:ℚ)/10000 ≤ (16019/10000)*(16019/10000)*(1734/10000)*(1734/10000))
  have p := mul_le_mul hi hj (by norm_num) (le_trans (by norm_num) hi)
  have q := mul_le_mul p hd (by norm_num) (le_trans (by norm_num) p)
  exact mul_le_mul q hs (by norm_num) (le_trans (by norm_num) q)
end AlphaBoard
#print axioms AlphaBoard.lower_sample_cell
#print axioms AlphaBoard.good_sample

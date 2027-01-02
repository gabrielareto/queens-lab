import Local

/-! Local regularity of row and sum-diagonal residuals for ordinary boards.
On the overlap of two sum diagonals the column and difference coordinates
move by the index gap. The two missing end pieces are counted separately. -/
namespace AlphaBoard
open Finset QD.Queens QD.Queens.StartFit
variable {n : ℕ} {q : Label n → ℚ}

private def Near (C e x y : ℚ) : Prop :=
  |x| ≤ C ∧ |y| ≤ C ∧ |x-y| ≤ e

private theorem Near.mul {C e x y D f s t : ℚ} (h : Near C e x y) (g : Near D f s t) :
    Near (C*D) (e*D+C*f) (x*s) (y*t) := by
  have hc := (abs_nonneg x).trans h.1
  have he := (abs_nonneg _).trans h.2.2
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.1 g.1 (abs_nonneg _) hc
  · rw [abs_mul]
    exact mul_le_mul h.2.1 g.2.1 (abs_nonneg _) hc
  · rw [show x*s-y*t = (x-y)*s + y*(s-t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul h.2.2 g.1 (abs_nonneg _) he)
      (mul_le_mul h.2.1 g.2.2 (abs_nonneg _) hc)

private lemma factor_bound (hq : GoodFactors q) (l : Label n) : |q l| ≤ 6 := by
  rw [abs_of_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1/6) (hq l).1)]
  exact (hq l).2

private def rawCell (q : Label n → ℚ) (i j : Fin n) : ℚ :=
  q (rowTag i) * q (colTag j) * q (.inr (.inl (diff (i,j)))) *
    q (.inr (.inr (QD.Queens.plus (i,j))))

private lemma close_self (n i : ℕ) : Close n i i := by simp [Close, gapNat]

private theorem raw_near (hq : GoodFactors q) (hc : SmallChanges q)
    (i j k l : Fin n) (hr : Close n i.val k.val) (hk : Close n j.val l.val)
    (hd : Close n (diff (i,j)).val (diff (k,l)).val)
    (hp : Close n (QD.Queens.plus (i,j)).val (QD.Queens.plus (k,l)).val) :
    Near 1296 (1/10^14) (rawCell q i j) (rawCell q k l) := by
  have aux {a b : Label n} (h : |q a-q b| ≤ 1/10^18) : Near 6 (1/10^18) (q a) (q b) :=
    ⟨factor_bound hq _,factor_bound hq _,h⟩
  have H := (((aux (hc.1 i k hr)).mul (aux (hc.2.1 j l hk))).mul
    (aux (hc.2.2.1 _ _ hd))).mul (aux (hc.2.2.2 _ _ hp))
  exact ⟨H.1.trans (by norm_num), H.2.1.trans (by norm_num), H.2.2.trans (by norm_num)⟩

private lemma raw_bound (hq : GoodFactors q) (hc : SmallChanges q)
    (i j : Fin n) : |rawCell q i j| ≤ 1296 :=
  (raw_near hq hc i j i j (close_self _ _) (close_self _ _) (close_self _ _)
    (close_self _ _)).1

private lemma row_sum (q : Label n → ℚ) (i : Fin n) :
    qrowErr q i = (∑ k, rawCell q i k) / n - 1 := by
  rw [sum_div]
  rfl

theorem row_change {n : ℕ} (hn : 0 < n) {q : Label n → ℚ} (hq : GoodFactors q) (hc : SmallChanges q)
    (i j : Fin n) (h : Close n i.val j.val) :
    |qrowErr q i - qrowErr q j| ≤ 1/10^8 := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have step (k : Fin n) : |rawCell q i k - rawCell q j k| ≤ 1/10^14 := by
    refine (raw_near hq hc i k j k h (close_self _ _) ?_ ?_).2.2
    · simpa only [Close, diff, gapNat, Nat.add_sub_add_right] using h
    · simpa only [Close, QD.Queens.plus, gapNat, Nat.add_sub_add_right] using h
  rw [row_sum,row_sum,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hn',
    div_le_iff₀ hn',← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun k _ => step k)).trans
  rw [card_univ, Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn']

private def line (q : Label n → ℚ) (i : Fin (2*n-1)) (r : Fin n) : ℚ :=
  ∑ c : Fin n, if r.val + c.val = i.val then rawCell q r c else 0

private lemma line_hit (q : Label n → ℚ) (i : Fin (2*n-1)) (r : Fin n)
    (h : r.val ≤ i.val ∧ i.val < r.val + n) :
    ∃ c : Fin n, r.val+c.val = i.val ∧ line q i r = rawCell q r c := by
  let c : Fin n := ⟨i.val-r.val, by omega⟩
  have he : r.val+c.val = i.val := by dsimp [c]; omega
  refine ⟨c,he,?_⟩
  unfold line
  rw [sum_eq_single_of_mem c (mem_univ c), ite_eq_left he]
  intro d _ hd
  exact ite_eq_right (fun h' => hd (Fin.ext (by omega)))

private lemma line_miss (q : Label n → ℚ) (i : Fin (2*n-1)) (r : Fin n)
    (h : ¬ (r.val ≤ i.val ∧ i.val < r.val + n)) : line q i r = 0 := by
  unfold line
  exact sum_eq_zero fun c _ => ite_eq_right (by omega)

private lemma sum_line (q : Label n → ℚ) (i : Fin (2*n-1)) :
    qproject (qcell q) (.inr i) = (∑ r, line q i r) / n := by
  unfold qproject
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  unfold line
  rw [sum_div]
  apply sum_congr rfl
  intro c _
  simp [labels, QD.Queens.plus, Fin.ext_iff, eq_comm, qcell, rawCell, ite_div]

/-- The mask of either unmatched piece is an interval of at most j-i rows. -/
private def edge (i j offset : ℕ) (r : Fin n) : ℚ :=
  if i < r.val + offset ∧ r.val + offset ≤ j then 1296 else 0

private lemma edge_nonneg (i j offset : ℕ) (r : Fin n) : 0 ≤ edge i j offset r := by
  unfold edge
  split <;> norm_num

private lemma sum_edge (n i j offset : ℕ) :
    (∑ r : Fin n, edge i j offset r) ≤ ((j-i:ℕ):ℚ)*1296 := by
  let L : Finset (Fin n) := univ.filter (fun r => i < r.val + offset ∧ r.val + offset ≤ j)
  have hc : L.card ≤ j-i := by
    rw [← card_range (j-i)]
    apply card_le_card_of_injOn (fun r : Fin n => j - (r.val + offset))
    · intro r hr
      have hh := (mem_filter.mp hr).2
      exact mem_range.mpr (show j - (r.val + offset) < j-i by omega)
    · intro r hr s hs he
      have h₁ := (mem_filter.mp hr).2
      have h₂ := (mem_filter.mp hs).2
      dsimp only at he
      exact Fin.ext (by omega)
  unfold edge
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)

private lemma transfer_close {i j u v : ℕ} (h : Close n i j)
    (e : gapNat u v = gapNat i j) : Close n u v :=
  Eq.mpr (congrArg (fun x : ℕ => x * 10^24 ≤ n) e) h

private lemma line_change (hq : GoodFactors q) (hc : SmallChanges q)
    (i j : Fin (2*n-1)) (h : Close n i.val j.val) (hij : i.val ≤ j.val) (r : Fin n) :
    |line q i r - line q j r| ≤ 1/10^14 + edge i j 0 r + edge i j n r := by
  have e0 := edge_nonneg i j 0 r
  have en := edge_nonneg i j n r
  by_cases hi : r.val ≤ i.val ∧ i.val < r.val+n
  · obtain ⟨x,hx,he⟩ := line_hit q i r hi
    rw [he]
    by_cases hj : r.val ≤ j.val ∧ j.val < r.val+n
    · obtain ⟨y,hy,hf⟩ := line_hit q j r hj
      rw [hf]
      have hcol : Close n x.val y.val := by
        have hg : gapNat x.val y.val = gapNat i.val j.val := by
          unfold gapNat; omega
        exact transfer_close h hg
      have hdiff : Close n (diff (r,x)).val (diff (r,y)).val := by
        have hg : gapNat (diff (r,x)).val (diff (r,y)).val = gapNat i.val j.val := by
          simp only [gapNat, diff]; omega
        exact transfer_close h hg
      have hplus : Close n (QD.Queens.plus (r,x)).val (QD.Queens.plus (r,y)).val := by
        simpa only [QD.Queens.plus,hx,hy] using h
      apply (raw_near hq hc r x r y (close_self _ _) hcol hdiff hplus).2.2.trans
      linarith only [e0,en]
    · have hlast : edge i j n r = 1296 := ite_eq_left (by omega)
      rw [line_miss q j r hj,sub_zero,hlast]
      apply (raw_bound hq hc r x).trans
      linarith only [e0]
  · rw [line_miss q i r hi]
    by_cases hj : r.val ≤ j.val ∧ j.val < r.val+n
    · obtain ⟨y,hy,hf⟩ := line_hit q j r hj
      have hfirst : edge i j 0 r = 1296 := ite_eq_left (by omega)
      rw [hf,zero_sub,abs_neg,hfirst]
      apply (raw_bound hq hc r y).trans
      linarith only [en]
    · rw [line_miss q j r hj,sub_zero,abs_zero]
      linarith only [e0,en]

private lemma proj_change (hn : 0 < n) (hq : GoodFactors q) (hc : SmallChanges q)
    (i j : Fin (2*n-1)) (h : Close n i.val j.val) (hij : i.val ≤ j.val) :
    |qproject (qcell q) (.inr i) - qproject (qcell q) (.inr j)| ≤ 1/10^10 := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hs : ((j.val-i.val:ℕ):ℚ)*10^24 ≤ (n:ℚ) := by
    have hg : gapNat i.val j.val = j.val-i.val := by unfold gapNat; omega
    rw [Close,hg] at h
    exact_mod_cast h
  rw [sum_line,sum_line,← sub_div,abs_div,abs_of_pos hn',div_le_iff₀ hn',← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) (fun r _ => line_change hq hc i j h hij r)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [sum_edge n i j 0, sum_edge n i j n, hs, hn']

theorem plus_change {n : ℕ} (hn : 0 < n) {q : Label n → ℚ} (hq : GoodFactors q) (hc : SmallChanges q)
    (i j : Fin (2*n-1)) (h : Close n i.val j.val) :
    |qdiagErr q (.inr i) - qdiagErr q (.inr j)| ≤ 1/10^8 := by
  have hp : |qproject (qcell q) (.inr i) - qproject (qcell q) (.inr j)| ≤ 1/10^10 := by
    rcases le_total i.val j.val with hij | hji
    · exact proj_change hn hq hc i j h hij
    · rw [abs_sub_comm]
      have h' : Close n j.val i.val := by
        have he : gapNat j.val i.val = gapNat i.val j.val := add_comm _ _
        rwa [Close,he]
      exact proj_change hn hq hc j i h' hji
  have hv : |qvac q (.inr i) - qvac q (.inr j)| ≤ 1/10^18 := hc.2.2.2 i j h
  unfold qdiagErr
  rw [sub_sub_sub_cancel_right, ← sub_add_sub_comm]
  apply (abs_add_le _ _).trans
  linarith only [hv,hp]

#check @row_change
#check @plus_change
#print axioms row_change
#print axioms plus_change
end AlphaBoard

import Local

/-! No endpoint continuity of a piecewise polynomial is assumed here.
An interval of indices of a fixed length also exists near a boundary. -/
namespace AlphaBoard
open Finset

theorem close_window {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (i : Fin m) :
    ∃ S : Finset (Fin m), n < 10^24 * S.card ∧
      ∀ j ∈ S, Close n i.val j.val := by
  let d := n / 10^24
  have hd : d < m := lt_of_lt_of_le (Nat.div_lt_self hn (show 1 < 10^24 by decide)) hm
  let b := min i.val (m-(d+1))
  have hb : b+d < m := by unfold b; omega
  have hi : b ≤ i.val ∧ i.val ≤ b+d := by unfold b; omega
  let e : Fin (d+1) ↪ Fin m :=
    ⟨fun k => ⟨b + k.val, by omega⟩, by
      intro k l he
      have hh : b+k.val = b+l.val := congrArg Fin.val he
      ext
      exact Nat.add_left_cancel hh⟩
  refine ⟨univ.map e, ?_, ?_⟩
  · rw [card_map,card_univ,Fintype.card_fin]
    exact Nat.lt_mul_div_succ n (by decide)
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj
    have H : gapNat i.val (e k).val ≤ d := by
      change gapNat i.val (b+k.val) ≤ d
      unfold gapNat
      omega
    unfold Close
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ H).trans (Nat.mul_div_le _ _)

/-- The mean-square allowance could be much larger than the one used for
the price estimate. A fixed positive fraction of the entries would have
to be large in order to violate the maximum. -/
theorem max_of_energy {n m : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (f : Fin m → ℚ)
    (hE : (∑ i, (f i)^2) ≤ (n:ℚ)/10^36)
    (hM : ∀ i j, Close n i.val j.val → |f i - f j| ≤ 1/10^8)
    (i : Fin m) : |f i| ≤ 1/100000 := by
  by_contra! h
  obtain ⟨S,hs,hc⟩ := close_window hn hm i
  have low (j : Fin m) (hj : j ∈ S) : (1:ℚ)/10^12 ≤ (f j)^2 := by
    have hm' := hM i j (hc j hj)
    have hl : (1:ℚ)/10^6 ≤ |f j| := by
      linarith only [h,hm',abs_sub_abs_le_abs_sub (f i) (f j)]
    have t := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/10^6) hl 2
    rw [sq_abs] at t
    exact le_trans (by norm_num : (1:ℚ)/10^12 ≤ (1/10^6)^2) t
  have summed := (sum_le_sum low).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => sq_nonneg (f j))).trans hE)
  rw [sum_const,nsmul_eq_mul] at summed
  have tall : (n:ℚ) < 10^24 * (S.card:ℚ) := by exact_mod_cast hs
  linarith only [summed,tall]

end AlphaBoard
#print axioms AlphaBoard.max_of_energy

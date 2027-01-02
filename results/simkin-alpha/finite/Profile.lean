module
public import Base

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Adapted from R3.H2, Apache-2.0. See SOURCES.md. -/
-- Compare
/-!
Finite dual comparison for Simkin R3.H2, following the comparison of 2026-12-30.
For each fixed within-block row, the diagonal labels inject into the fine board.
A tangent bound before averaging avoids a separate convexity argument.
The profile and cost follow @bigdegenenergy's reduction R3 in open-math-agents.
-/
namespace Simkin
open Finset
noncomputable section

def g (x : ℝ) : ℝ := Real.exp x - 1 - x

def energy {n : ℕ} (u v : Fin n → ℝ) (y z : ℕ → ℝ) : ℝ :=
  (∑ i, ∑ j, Real.exp (u i + v j + y (i.val+j.val) + z (i.val + (Fin.rev j).val)) / n)
  - (∑ i, u i) - (∑ j, v j) - n
  + ∑ k ∈ range (2*n-1), (g (y k) + g (z k))

private lemma g_nonneg (x : ℝ) : 0 ≤ g x := by
  unfold g
  linarith only [Real.add_one_le_exp x]

private lemma tangent (x a : ℝ) (ha : 0 < a) :
    a * (1 + x - Real.log a) ≤ Real.exp x := by
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - Real.log a)) ha.le
  rw [Real.exp_sub, Real.exp_log ha, mul_div_cancel₀ _ ha.ne'] at H
  linarith only [H]

private def mass {m : ℕ} (p : Fin m → Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0

private def slackCost {m : ℕ} (p : Fin m → Fin m → ℝ) : ℝ :=
  ∑ k ∈ range (2*m), (1 - mass p k) * Real.log (1 - mass p k)

private lemma group_mass {m : ℕ} (p : Fin m → Fin m → ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ range (2*m-1), mass p k * f k =
      ∑ i : Fin m, ∑ j : Fin m, p i j * f (i.val+j.val) := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hij : i.val + j.val < 2*m-1 := by omega
  simp [ite_mul, hij]

private lemma sum_p {m : ℕ} (p : Fin m → Fin m → ℝ)
    (hrow : ∀ i, ∑ j, p i j = 1) : ∑ i, ∑ j, p i j = (m : ℝ) := by
  simp [hrow]

private lemma coarse_diag {m : ℕ} (hm : 0 < m) (p : Fin m → Fin m → ℝ)
    (hrow : ∀ i, ∑ j, p i j = 1) (hd : ∀ k, 0 < 1 - mass p k) (x : ℕ → ℝ) :
    -(m : ℝ) - slackCost p ≤
      (∑ i : Fin m, ∑ j : Fin m, p i j * x (i.val+j.val)) +
      ∑ k ∈ range (2*m-1), g (x k) := by
  have he : mass p (2*m-1) = 0 := by
    unfold mass
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega)]
  have he' : slackCost p =
      ∑ k ∈ range (2*m-1), (1 - mass p k) * Real.log (1 - mass p k) := by
    have H := sum_range_succ (fun k => (1 - mass p k) * Real.log (1 - mass p k)) (2*m-1)
    rw [show 2*m-1+1 = 2*m by omega] at H
    simpa [he, slackCost] using H
  have hs : ∑ k ∈ range (2*m-1), mass p k = (m : ℝ) := by
    simpa only [mul_one, sum_p p hrow] using group_mass p (fun _ => 1)
  rw [← group_mass, he', ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (2*m-1), (-mass p k - (1-mass p k) * Real.log (1-mass p k)) := by
      rw [sum_sub_distrib, sum_neg_distrib, hs]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      unfold g
      linarith only [tangent (x k) _ (hd k)]

private lemma coarse_diag_rev {m : ℕ} (hm : 0 < m) (p : Fin m → Fin m → ℝ)
    (hrow : ∀ i, ∑ j, p i j = 1) (hd : ∀ k, 0 < 1 - mass p k)
    (hrev : ∀ i j, p i (Fin.rev j) = p i j) (x : ℕ → ℝ) :
    -(m : ℝ) - slackCost p ≤
      (∑ i : Fin m, ∑ j : Fin m, p i j * x (i.val+(Fin.rev j).val)) +
      ∑ k ∈ range (2*m-1), g (x k) := by
  apply (coarse_diag hm p hrow hd x).trans
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  simpa only [Fin.revPerm_apply, hrev] using
    (Equiv.sum_comp Fin.revPerm (fun j : Fin m => p i j * x (i.val + j.val))).symm

private lemma cell_tangent (u v y z p m t n : ℝ)
    (hp : 0 < p) (hm : 0 < m) (ht : 0 < t) (hn : 0 < n) :
    p * (1 - Real.log (n / (t*m))) - p * Real.log (m*p) +
      p*u + p*v + p*y + p*z ≤ t * (Real.exp (u+v+y+z) / n) := by
  have ha : 0 < n / (t*m) * (m*p) := by positivity
  have H := mul_le_mul_of_nonneg_left (tangent (u+v+y+z) _ ha) (div_pos ht hn).le
  rw [Real.log_mul (by positivity) (by positivity)] at H
  have hscale : t / n * (n / (t*m) * (m*p)) = p := by field_simp
  rw [← mul_assoc (t / n) (n / (t*m) * (m*p)), hscale] at H
  calc
    _ = p * (1 + (u+v+y+z) - (Real.log (n / (t*m)) + Real.log (m*p))) := by ring
    _ ≤ t / n * Real.exp (u+v+y+z) := H
    _ = _ := by ring

private lemma coarse_bound {m t n : ℕ} (hm : 0 < m) (ht : 0 < t) (hn : 0 < n)
    (p : Fin m → Fin m → ℝ) (hp : ∀ i j, 0 < p i j)
    (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hrev : ∀ i j, p i (Fin.rev j) = p i j) (hd : ∀ k, 0 < 1 - mass p k)
    (c : ℝ) (hc : c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * slackCost p) / m)
    (u v : Fin m → ℝ) (y z : ℕ → ℝ) :
    -(m : ℝ) - m * Real.log (n / ((t : ℝ)*m)) - m * (c-3) ≤
      (t : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        Real.exp (u i + v j + y (i.val+j.val) + z (i.val + (Fin.rev j).val)) / n)
      - (∑ i, u i) - (∑ j, v j)
      + (∑ k ∈ range (2*m-1), g (y k)) + (∑ k ∈ range (2*m-1), g (z k)) := by
  have H := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ =>
      cell_tangent (u i) (v j) (y (i.val+j.val)) (z (i.val+(Fin.rev j).val))
        (p i j) m t n (hp i j) (by positivity) (by positivity) (by positivity)))
  have hu : (∑ i, ∑ j, p i j * u i) = ∑ i, u i := by
    simp_rw [← sum_mul, hrow, one_mul]
  have hv : (∑ i, ∑ j, p i j * v j) = ∑ j, v j := by
    rw [sum_comm]
    simp_rw [← sum_mul, hcol, one_mul]
  have h0 : (∑ i, ∑ j, p i j * (1 - Real.log (n / ((t : ℝ)*m)))) =
      (m : ℝ) * (1 - Real.log (n / ((t : ℝ)*m))) := by
    simp_rw [← sum_mul, sum_p p hrow]
  simp only [sum_add_distrib, sum_sub_distrib, hu, hv, h0, ← mul_sum] at H
  have hC : (m : ℝ) * (c-3) =
      (∑ i, ∑ j, p i j * Real.log (m * p i j)) + 2 * slackCost p := by
    rw [hc, add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]
  rw [hC]
  linarith only [H, coarse_diag hm p hrow hd y, coarse_diag_rev hm p hrow hd hrev z]

/-- For fixed within-block row, the column offsets give disjoint, consecutive blocks. -/
private lemma blocks (t m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range t, ∑ j ∈ range m, f (t*j + b)) = ∑ j ∈ range (t*m), f j := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

private lemma blocks_fin (t m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range t, ∑ j : Fin m, f (t*j.val + b)) = ∑ j ∈ range (t*m), f j := by
  rw [← blocks t m f]
  apply sum_congr rfl
  intro b _
  exact Fin.sum_univ_eq_sum_range (fun j => f (t*j + b)) m

private lemma diag_B {m t n r : ℕ} (_ht : 0 < t) (hm : 0 < m) (hn : n = t*m+r)
    (s : ℕ) (hs : s ≤ r) (x : ℕ → ℝ) :
    (∑ a ∈ range t, ∑ b ∈ range t, ∑ k ∈ range (2*m-1), g (x (a+s + (t*k + b)))) ≤
      (t : ℝ) * ∑ k ∈ range (2*n-1), g (x k) := by
  have H (a : ℕ) (ha : a ∈ range t) :
      (∑ b ∈ range t, ∑ k ∈ range (2*m-1), g (x (a+s + (t*k + b)))) ≤
      ∑ k ∈ range (2*n-1), g (x k) := by
    rw [blocks t (2*m-1) (fun k => g (x (a+s+k)))]
    have htm := Nat.mul_le_mul_left t hm
    have hl : a+s+t*(2*m-1) ≤ 2*n-1 := by
      rw [mem_range] at ha
      rw [Nat.mul_sub, show t*(2*m) = 2*(t*m) by ring, Nat.mul_one]
      omega
    have HB := sum_le_sum_of_subset_of_nonneg (f := fun k => g (x k))
      (range_mono hl) (fun k _ _ => g_nonneg _)
    rw [sum_range_add] at HB
    exact (le_add_of_nonneg_left (sum_nonneg fun k _ => g_nonneg _)).trans HB
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum H

private lemma diag_B_rev {m t n r : ℕ} (ht : 0 < t) (hm : 0 < m) (hn : n = t*m+r)
    (x : ℕ → ℝ) :
    (∑ a ∈ range t, ∑ b ∈ range t, ∑ k ∈ range (2*m-1), g (x (a+r + (t*k + (t-1-b))))) ≤
      (t : ℝ) * ∑ k ∈ range (2*n-1), g (x k) := by
  apply le_trans _ (diag_B ht hm hn r le_rfl x)
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  exact sum_range_reflect (fun b => ∑ k ∈ range (2*m-1), g (x (a+r+(t*k+b)))) t

private lemma axis_B {m t n r : ℕ} (hn : n = t*m+r) (u : ℕ → ℝ)
    (hu : ∀ i < n, u i ≤ 76) :
    (t : ℝ) * ((∑ i ∈ range n, u i) - 76*r) ≤
      ∑ a ∈ range t, ∑ _b ∈ range t, ∑ i : Fin m, u (t*i.val+a) := by
  have ht : (∑ i ∈ range r, u (t*m+i)) ≤ 76*(r : ℝ) := by
    have h := sum_le_sum (s := range r) (fun i hi =>
      hu (t*m+i) (by rw [mem_range] at hi; omega))
    simpa [mul_comm] using h
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [blocks_fin t m u]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [hn, sum_range_add]
  linarith only [ht]

private lemma cells_B {m t n r : ℕ} (hn : n = t*m+r) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ a ∈ range t, ∑ b ∈ range t, ∑ i : Fin m, ∑ j : Fin m, f (t*i.val+a) (t*j.val+b))
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
  have H (a : ℕ) :
      (∑ b ∈ range t, ∑ i : Fin m, ∑ j : Fin m, f (t*i.val+a) (t*j.val+b)) =
      ∑ i : Fin m, ∑ j ∈ range (t*m), f (t*i.val+a) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact blocks_fin t m (f (t*i.val+a))
  simp_rw [H]
  rw [blocks_fin t m (fun i => ∑ j ∈ range (t*m), f i j)]
  have hs : range (t*m) ⊆ range n := range_mono (by omega)
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range (t*m), f i j :=
      sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sum_nonneg fun j _ => hf i j)
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hf i j)

private lemma rev_idx {m t n r : ℕ} (hn : n = t*m+r) (j : Fin m) {b : ℕ} (hb : b < t) :
    n - 1 - (t*j.val+b) = r + (t*(Fin.rev j).val + (t-1-b)) := by
  have h : (Fin.rev j).val + 1 + j.val = m := by
    simp only [Fin.val_rev]
    omega
  have h' := congrArg (fun z => t*z) h
  simp only [Nat.mul_add, Nat.mul_one] at h'
  omega

private def cell (n : ℕ) (u v y z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  Real.exp (u i + v j + y (i+j) + z (i + (n-1-j))) / n

private lemma block_bound {m t n r : ℕ} (hm : 0 < m) (ht : 0 < t) (hn : n = t*m+r)
    (p : Fin m → Fin m → ℝ) (hp : ∀ i j, 0 < p i j)
    (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hrev : ∀ i j, p i (Fin.rev j) = p i j) (hd : ∀ k, 0 < 1 - mass p k)
    (c : ℝ) (hc : c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * slackCost p) / m)
    (u v y z : ℕ → ℝ) (a b : ℕ) (hb : b < t) :
    -(m : ℝ) - m * Real.log (n / ((t : ℝ)*m)) - m * (c-3) ≤
      (t : ℝ) * (∑ i : Fin m, ∑ j : Fin m, cell n u v y z (t*i.val+a) (t*j.val+b))
      - (∑ i : Fin m, u (t*i.val+a)) - (∑ j : Fin m, v (t*j.val+b))
      + (∑ k ∈ range (2*m-1), g (y (a+0+(t*k+b))))
      + (∑ k ∈ range (2*m-1), g (z (a+r+(t*k+(t-1-b))))) := by
  have h0 : 0 < n := by rw [hn]; positivity
  have h1 (i j : Fin m) : t*i.val+a + (t*j.val+b) = a+0 + (t*(i.val+j.val)+b) := by ring
  have h2 (i j : Fin m) :
      t*i.val+a + (n-1-(t*j.val+b)) = a+r + (t*(i.val+(Fin.rev j).val)+(t-1-b)) := by
    rw [rev_idx hn j hb]
    ring
  simpa only [cell, h1, h2] using
    coarse_bound hm ht h0 p hp hrow hcol hrev hd c hc
      (fun i => u (t*i.val+a)) (fun j => v (t*j.val+b))
      (fun k => y (a+0+(t*k+b))) (fun k => z (a+r+(t*k+(t-1-b))))

private lemma log_penalty {m t n r : ℕ} (hm : 0 < m) (ht : 0 < t) (hn : n = t*m+r) :
    (t : ℝ) * m * Real.log (n / ((t : ℝ)*m)) ≤ r := by
  have hn' : 0 < n := by rw [hn]; positivity
  have htm : 0 < (t : ℝ) * m := by positivity
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < n / ((t : ℝ)*m) by positivity)) htm.le
  rw [mul_sub, mul_div_cancel₀ _ htm.ne', mul_one] at h
  have h' : (n : ℝ) = t*(m : ℝ)+r := by exact_mod_cast hn
  linarith only [h, h']

private lemma assemble {n m t r : ℕ} (hm : 0 < m) (ht : 0 < t) (hn : n = t*m+r)
    (p : Fin m → Fin m → ℝ) (hp : ∀ i j, 0 < p i j)
    (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hrev : ∀ i j, p i (Fin.rev j) = p i j) (hd : ∀ k, 0 < 1 - mass p k)
    (c : ℝ) (hc : c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * slackCost p) / m)
    (u v y z : ℕ → ℝ) (hu : ∀ i < n, u i ≤ 76) (hv : ∀ j < n, v j ≤ 76) :
    -2 * (n : ℝ) - (t : ℝ)*m*(c-3) - 152*r ≤
      (∑ i ∈ range n, ∑ j ∈ range n, cell n u v y z i j) - (∑ i ∈ range n, u i)
      - (∑ j ∈ range n, v j) - n + ∑ k ∈ range (2*n-1), (g (y k) + g (z k)) := by
  have h := sum_le_sum (s := range t) (fun a _ =>
    sum_le_sum (s := range t) (fun b hb =>
      block_bound hm ht hn p hp hrow hcol hrev hd c hc u v y z a b (mem_range.mp hb)))
  let C := -(m : ℝ) - m * Real.log (n / ((t : ℝ)*m)) - m * (c-3)
  have hc' : (∑ _a ∈ range t, ∑ _b ∈ range t, C) = (t : ℝ) * (t*C) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
  rw [hc'] at h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have hv' := axis_B hn v hv
  rw [sum_comm (f := fun a b => ∑ j : Fin m, v (t*j.val+a))] at hv'
  have hu' := axis_B hn u hu
  have hy := diag_B ht hm hn 0 (Nat.zero_le _) y
  have hz := diag_B_rev ht hm hn z
  have hf := cells_B hn (cell n u v y z) (fun i j => by unfold cell; positivity)
  have ht' : 0 < (t : ℝ) := by positivity
  have hcost : -(n : ℝ) - (t : ℝ)*m*(c-3) ≤ (t : ℝ)*C := by
    have hn' : (n : ℝ) = t*(m : ℝ)+r := by exact_mod_cast hn
    unfold C
    linarith only [hn', log_penalty hm ht hn]
  rw [sum_add_distrib]
  apply le_of_mul_le_mul_left _ ht'
  linarith only [h, hu', hv', hy, hz, mul_le_mul_of_nonneg_left hf ht'.le,
    mul_le_mul_of_nonneg_left hcost ht'.le]

private def extendAxis {n : ℕ} (u : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then u ⟨i, hi⟩ else 0

theorem comparison {n m t r : ℕ} (hm : 0 < m) (ht : 0 < t) (hn : n = t*m+r)
    (p : Fin m → Fin m → ℝ) (hp : ∀ i j, 0 < p i j)
    (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hrev : ∀ i j, p i (Fin.rev j) = p i j)
    (hd : ∀ k : ℕ, 0 < 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0)
    (c : ℝ) (hc : c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ range (2*m), let d := 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0; d * Real.log d) / m)
    (u v : Fin n → ℝ) (y z : ℕ → ℝ) (hu : ∀ i, u i ≤ 76) (hv : ∀ j, v j ≤ 76) :
    -2 * (n : ℝ) - (t : ℝ) * m * (c-3) - 152 * r ≤ energy u v y z := by
  have hu' (i : ℕ) (hi : i < n) : extendAxis u i ≤ 76 := by
    simpa [extendAxis, hi] using hu ⟨i, hi⟩
  have hv' (i : ℕ) (hi : i < n) : extendAxis v i ≤ 76 := by
    simpa [extendAxis, hi] using hv ⟨i, hi⟩
  have h := assemble hm ht hn p hp hrow hcol hrev hd c hc
    (extendAxis u) (extendAxis v) y z hu' hv'
  have he (f : Fin n → ℝ) : ∑ i ∈ range n, extendAxis f i = ∑ i, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [extendAxis]
  have hcell :
      (∑ i ∈ range n, ∑ j ∈ range n, cell n (extendAxis u) (extendAxis v) y z i j) =
      (∑ i : Fin n, ∑ j : Fin n,
        Real.exp (u i + v j + y (i.val+j.val) + z (i.val + (Fin.rev j).val)) / n) := by
    simp only [← Fin.sum_univ_eq_sum_range]
    simp [cell, extendAxis, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]
  rw [he, he, hcell] at h
  exact h

end
end Simkin

-- Finish
namespace Simkin
open QD QD.Queens QD.Queens.StartFit Finset Real Filter OMA.S_oeis_a000170
noncomputable section
variable {n : ℕ}

def extendDiag (f : Fin (2*n-1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < 2*n-1 then f ⟨k,h⟩ else 0

def posDiag (x : Label n → ℝ) := extendDiag (n:=n) fun k => x (.inr (.inr k))
def negDiag (x : Label n → ℝ) := extendDiag (n:=n) fun k => x (.inr (.inl k))

lemma pos_eval (x : Label n → ℝ) (k : Fin (2*n-1)) :
    posDiag x k.val = x (.inr (.inr k)) := by simp [posDiag, extendDiag]

lemma neg_eval (x : Label n → ℝ) (k : Fin (2*n-1)) :
    negDiag x k.val = x (.inr (.inl k)) := by simp [negDiag, extendDiag]

lemma energy_eq (hn : 0 < n) (x : Label n → ℝ) :
    energy (fun i => x (rowTag i)) (fun j => x (colTag j)) (posDiag x) (negDiag x) =
    reduced n x := by
  have cell (i j : Fin n) :
      exp (x (rowTag i) + x (colTag j) + posDiag x (i.val+j.val) +
        negDiag x (i.val+j.rev.val)) / n = prices x (labels (i,j)) := by
    rw [show i.val+j.val = (plus (i,j)).val from rfl,
        show i.val+j.rev.val = (diff (i,j)).val by simp [diff,Fin.val_rev]; omega,
        pos_eval,neg_eval,prices,along_xy]
    congr 2
    ring
  unfold energy reduced objective
  simp only [cell]
  rw [cells, ← Fin.sum_univ_eq_sum_range
    (fun k => g (posDiag x k) + g (negDiag x k)) (2*n-1)]
  have h : 1 ≤ 2*n := by omega
  simp only [pos_eval,neg_eval,g,sum_add_distrib,sum_sub_distrib,
    Label,Diag,Fintype.sum_sum_type,rowTag,colTag,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub h,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring


end
end Simkin

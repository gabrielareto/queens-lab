module
public import Lower

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
noncomputable section
namespace Border
open QD QD.Queens QD.Queens.StartFit Finset Real Filter OMA.S_oeis_a000170

private def p4 (i j : Fin 4) : ℝ :=
  if (i.val = 0 ∨ i.val = 3) ↔ (j.val = 0 ∨ j.val = 3) then 1/8 else 3/8

set_option maxHeartbeats 1500000 in
lemma costs_nonempty : costs.Nonempty := by
  let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p4 i j else 0
  refine ⟨3 + ((∑ i, ∑ j, p4 i j * log (4 * p4 i j)) +
    2 * ∑ k ∈ range 8, d k * log (d k)) / 4,4,by decide,p4,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    unfold p4
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,p4]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,p4]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p4,Fin.val_rev]
  · intro k
    by_cases h : k < 7
    · interval_cases k <;> norm_num [Fin.sum_univ_succ,p4]
    · have h' (i j : Fin 4) : i.val + j.val ≠ k := by omega
      simp [h']
  · norm_num [d]

def alpha : ℝ := sInf costs

theorem finite_bridge {n : ℕ} (hn : 1224 ≤ n) {x : Label n → ℝ} (hx : Fitted x) :
    n*(1-alpha) - K/n ≤ reduced n x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have a : 1 - (reduced n x + K/n) / n ≤ alpha := by
    refine le_csInf costs_nonempty ?_
    intro c hc
    rw [sub_le_comm, le_div_iff₀ hn']
    linarith only [profile_bound hn hx c hc]
  rw [sub_le_comm, le_div_iff₀ hn'] at a
  linarith only [a]

def delta : ℝ := log 2 / 2 - 3/10

def gain {n : ℕ} (x : Label n → ℝ) : ℝ :=
  (log 2 - log (fullM x).det) / 2 - 3 * sqMass (support univ) (prices x) / 2

lemma sharp {n : ℕ} (hn : 2 ≤ n) {x : Label n → ℝ} (hx : Fitted x) :
    delta ≤ gain x ∧ (asFrame x).fit = log (n.factorial:ℝ) + reduced n x + gain x := by
  constructor
  · unfold delta gain
    linarith only [fitted_logdet hn hx]
  · rw [Frame.fit,logF,hx.start.size]
    change logT n (unscale x) + (log 2 - log (fullM x).det) / 2 -
      3 * sqMass (support univ) (prices x) / 2 = _
    unfold gain
    linarith only [hx.value]

theorem determinant_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < a n ∧ ∃ x : Label n → ℝ, Fitted x ∧ delta ≤ gain x ∧
      (n:ℝ)*(1-alpha) + gain x - ε ≤ log ((a n : ℝ) / n.factorial) := by
  have H := Cloitre.fittedAll (by norm_num : (0:ℝ) < 76) (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (K / (ε/2))
  filter_upwards [H,eventually_ge_atTop 1224,eventually_ge_atTop m] with n low hn hnm
  obtain ⟨x,hx⟩ := fittedAllOrders hn
  obtain ⟨hp,hq⟩ := low _ hx.start
  obtain ⟨ga,gb⟩ := sharp (by omega : 2 ≤ n) hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK : K / (n:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hm.trans_le (by exact_mod_cast hnm))
  refine ⟨hp,x,hx,ga,?_⟩
  unfold Cloitre.u at hq
  linarith only [hq,gb,finite_bridge hn hx,hK]

theorem prefactor (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      exp (log 2 / 2 - 3/10 - ε) ≤ (a n : ℝ) / (n.factorial * exp ((1-alpha)*n)) := by
  filter_upwards [determinant_lower ε he] with n h
  obtain ⟨hp,x,_,hg,hu⟩ := h
  have ha : 0 < (a n : ℝ) := by exact_mod_cast hp
  have L : (1-alpha)*n + (log 2 / 2 - 3/10 - ε) ≤ log ((a n : ℝ)/n.factorial) := by
    unfold delta at hg
    linarith only [hg,hu]
  rw [← div_div, le_div_iff₀ (exp_pos _), ← exp_add,add_comm]
  exact (exp_le_exp.mpr L).trans_eq (exp_log (by positivity))

end Border

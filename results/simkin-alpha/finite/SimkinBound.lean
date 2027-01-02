module
public import Entropy

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Bridge to the root limit. roots_of_cost by @bigdegenenergy, R3. See SOURCES.md. -/
noncomputable section
namespace Border
open Filter Real Green97 OMA.S_oeis_a000170 QD.Queens.StartFit
open scoped Topology

lemma roots_of_cost {q : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => Real.log n - Real.log (q n) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (q n : ℝ) ^ ((1 : ℝ) / n) / n) atTop (𝓝 (Real.exp (-a))) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (Real.continuous_exp.continuousAt.tendsto.comp h.neg).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_gt_atTop (a+1)),
    h.eventually (gt_mem_nhds (show a < a+1 by linarith))] with n hn hlog hcost
  have hp : 0 < q n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcost
    exact (not_lt_of_ge hlog.le) hcost
  have hq : 0 < (q n : ℝ) := by exact_mod_cast hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.exp (-(Real.log n - Real.log (q n) / n)) = _
  rw [neg_sub, Real.exp_sub, Real.exp_log hn', Real.rpow_def_of_pos hq]
  congr 2
  ring



theorem bounded_below : BddBelow costs := by
  obtain ⟨x,hx⟩ := fittedAllOrders (n:=1224) le_rfl
  refine ⟨1 - (reduced 1224 x + K/1224)/1224,?_⟩
  intro c hc
  have H := profile_bound le_rfl hx c hc
  norm_num at H
  linarith only [H]

theorem log_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(log n - alpha) + log n / 2 +
      log (2*Real.pi)/2 + delta - ε ≤ log (numQueens n) := by
  filter_upwards [determinant_lower ε he, eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨hp,x,_,hg,hu⟩ := h
  have ha : 0 < (a n : ℝ) := by exact_mod_cast hp
  rw [← counts]
  rw [log_div ha.ne' (by positivity)] at hu
  have hst := Stirling.le_log_factorial_stirling hn.ne'
  linarith only [hg,hu,hst]

theorem log_limit :
    Tendsto (fun n : ℕ => log n - log (numQueens n) / n) atTop (𝓝 alpha) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b h
    filter_upwards [entropy ((alpha-b)/2) (by linarith)] with n hn
    obtain ⟨c,hc,he⟩ := hn
    have H : alpha ≤ c := csInf_le bounded_below hc
    linarith
  · intro b h
    have hdelta : 0 < delta := by
      have hl : (2 : ℝ) / 3 ≤ log 2 := by
        convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
      unfold delta
      linarith
    filter_upwards [log_lower delta hdelta, eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
    have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn')
    have hp := log_nonneg (show (1:ℝ) ≤ 2*π by linarith [two_le_pi])
    apply lt_of_le_of_lt _ h
    rw [sub_le_comm, le_div_iff₀ hpos]
    linarith only [hn,hl,hp]

def rate (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (numQueens n : ℝ)^((1:ℝ)/n) / n) atTop (𝓝 (exp (-c)))

theorem simkin_rate : rate alpha := roots_of_cost log_limit

theorem rate_unique {c : ℝ} (hc : rate c) : c = alpha := by
  have h := tendsto_nhds_unique hc simkin_rate
  exact neg_injective (exp_injective h)

theorem bound_for_any_rate {c : ℝ} (hc : rate c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
     Real.sqrt 2 * exp (-3/10 - ε) ≤ (numQueens n : ℝ) / (n.factorial * exp ((1-c)*n)) := by
  rw [rate_unique hc]
  filter_upwards [prefactor ε he] with n hn
  rw [← counts, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ← exp_add]
  convert hn using 2
  ring

theorem conclusion : ∃ c : ℝ, rate c ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
     Real.sqrt 2 * exp (-3/10 - ε) ≤ (numQueens n : ℝ) / (n.factorial * exp ((1-c)*n)) :=
  ⟨alpha, simkin_rate, bound_for_any_rate simkin_rate⟩

end Border

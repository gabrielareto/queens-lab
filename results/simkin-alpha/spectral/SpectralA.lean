import SpectralATarget
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

namespace SpectralA
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {J R : E →ₗ[ℝ] E} {T : E →ₗ[ℝ] F} {A : F →ₗ[ℝ] F}

private theorem from_form (C : F →ₗ[ℝ] F) (sym : C.IsSymmetric)
    (low : ∀ v, 0 ≤ ⟪C v, v⟫)
    (high : ∀ v, ⟪C v, v⟫ ≤ 95 / 96 * ‖v‖ ^ 2)
    (v : F) : ‖C v‖ ≤ 95 / 96 * ‖v‖ := by
  have polar (x y : F) : 4 * ⟪C x, y⟫ ≤
      95 / 96 * (2 * ‖x‖^2 + 2 * ‖y‖^2) := by
    have eq : ⟪C y, x⟫ = ⟪C x, y⟫ := by rw [sym y x, real_inner_comm]
    have p := high (x+y)
    have m := low (x-y)
    have q := sq_nonneg ‖x-y‖
    rw [norm_sub_sq_real] at q
    rw [norm_add_sq_real] at p
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, eq] at p m
    linarith only [p,m,q]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : C v = 0
  · rw [hw, norm_zero]
    positivity
  have hp := polar (‖C v‖ • v) (‖v‖ • C v)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_norm] at hp
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwp : 0 < ‖C v‖ := norm_pos_iff.mpr hw
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * ‖C v‖^2 * ‖v‖ by positivity)
  linarith only [hp]

theorem Bounds.continuous (H : Bounds J R T A) (v : F) :
    ‖v - (1/4:ℝ) • A v‖ ≤ 95 / 96 * ‖v‖ := by
  let C : F →ₗ[ℝ] F := LinearMap.id - (1/4:ℝ) • A
  have hs : C.IsSymmetric := by
    intro x y
    change ⟪x - (1/4:ℝ) • A x, y⟫ = ⟪x, y - (1/4:ℝ) • A y⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      H.symmetry x y]
  have eval (x : F) : ⟪C x, x⟫ = ‖x‖^2 - 1/4 * ⟪A x, x⟫ := by
    change ⟪x - (1/4:ℝ) • A x, x⟫ = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  apply from_form C hs _ _ v
  · intro x
    rw [eval]
    linarith only [H.high x]
  · intro x
    rw [eval]
    linarith only [H.low x]

noncomputable def step (J R : E →ₗ[ℝ] E) (x : E) := x - (1/4:ℝ) • R (J x)

theorem Bounds.weighted_step (H : Bounds J R T A) (x : E) :
    ‖T (step J R x)‖ ≤ 239 / 240 * ‖T x‖ := by
  have id : T (step J R x) = (T x - (1/4:ℝ) • A (T x)) -
      (1/4:ℝ) • (T (R (J x)) - A (T x)) := by
    unfold step
    rw [map_sub, map_smul]
    module
  rw [id]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  linarith only [H.interp x, H.continuous (T x)]

theorem Bounds.nodal_step (H : Bounds J R T A) (x : E) :
    ‖step J R x‖ ≤ 3 / 4 * ‖x‖ + 8 * ‖T x‖ := by
  have id : step J R x = (3/4:ℝ) • x - (1/4:ℝ) • (R (J x) - x) := by
    unfold step
    module
  rw [id]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/4), abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  linarith only [H.smooth x]

theorem Bounds.lower (H : Bounds J R T A) (x : E) :
    ‖x‖ ≤ 7690 * ‖J x‖ := by
  have h := norm_le_norm_sub_add (T x) ((1/4:ℝ) • T (R (J x)))
  have he : T x - (1/4:ℝ) • T (R (J x)) = T (step J R x) := by
    rw [step, map_sub, map_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  have ht : ‖T x‖ ≤ 240 * ‖J x‖ := by
    linarith only [h, H.weighted_step x, H.weight (J x)]
  have g := norm_le_norm_sub_add x (R (J x))
  rw [norm_sub_rev] at g
  linarith only [ht, g, H.smooth x, H.scale (J x)]

theorem Bounds.stable [FiniteDimensional ℝ E] (H : Bounds J R T A) : Stable J := by
  have hi : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := H.lower x
    rw [hx, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  exact ⟨⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, H.lower⟩

end SpectralA


namespace SpectralA
variable {E : Type*} [NormedAddCommGroup E]

theorem target_nonneg (j : ℕ) (b : E) : 0 ≤ target j b := by
  apply le_min <;> positivity

theorem idle_iff (j : ℕ) (b : E) : ‖b‖ ≤ target j b ↔ b = 0 := by
  constructor
  · intro h
    have h' := (le_min_iff.mp h).2
    exact norm_le_zero_iff.mp (by linarith only [h'])
  · rintro rfl
    rw [norm_zero]
    exact target_nonneg _ _

theorem idle_absolute {j : ℕ} (hj : j ≤ 56) (b : E) (hb : ‖b‖ ≤ 1 / 10^48) :
    ‖b‖ < 1 / (10^31 * (2:ℝ)^j) := by
  apply hb.trans_lt
  apply one_div_lt_one_div_of_lt (by positivity)
  have hc : (2:ℝ)^j ≤ 2^56 := pow_le_pow_right₀ (by norm_num) hj
  linarith only [hc]

theorem decay (j : ℕ) : (239/240:ℝ) ^ cap j ≤ 1 / (2^j * 2^132) := by
  rw [cap, pow_mul, ← pow_add, ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem half_budget (j : ℕ) (b : E) (hb : ‖b‖ ≤ 1303) :
    80000 * (239/240:ℝ) ^ cap j * ‖b‖ ≤ target j b / 2 := by
  have p := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay j) (by norm_num : (0:ℝ) ≤ 80000)) (norm_nonneg b)
  apply p.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_min
  · rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have k := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2^j by positivity)
    linarith only [k, show (0:ℝ) ≤ 2^j by positivity]
  · rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have k := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j))
      (norm_nonneg b)
    linarith only [k,norm_nonneg b]
end SpectralA


namespace SpectralA
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {J R : E →ₗ[ℝ] E} {T : E →ₗ[ℝ] F} {A : F →ₗ[ℝ] F}

theorem Bounds.scaled_error (H : Bounds J R T A) (e : E) :
    ‖R (J e)‖ ≤ 769 * ‖e‖ ∧ ‖T (R (J e))‖ ≤ 192 * ‖e‖ := by
  constructor
  · linarith only [norm_le_norm_sub_add (R (J e)) e, H.smooth e, H.reconstruct e]
  · have eq : T (R (J e)) = (4:ℝ) • (T e - T (step J R e)) := by
      rw [step, map_sub, map_smul]
      module
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [H.weighted_step e, norm_sub_le (T e) (T (step J R e)),
      H.reconstruct e, norm_nonneg e]

/-- Every approximate iteration is allowed its own error vector. -/
theorem Bounds.after_steps (H : Bounds J R T A) (b : E) (d : ℕ → E) (start : d 0 = 0)
    (δ : ℝ) (hd : 0 ≤ δ) (n : ℕ)
    (roundoff : ∀ i < n, ‖d (i+1) - (d i - (1/4:ℝ) • R (J (d i) + b))‖ ≤ δ) :
    ‖T (R (J (d n) + b))‖ ≤ 4 * (239/240:ℝ)^n * ‖b‖ + 46080 * δ ∧
    ‖R (J (d n) + b)‖ ≤ 8000 * (239/240:ℝ)^n * ‖b‖ + 1500000 * δ := by
  induction n with
  | zero =>
    simp only [start, map_zero, zero_add, pow_zero]
    constructor
    · linarith only [H.weight b, hd]
    · linarith only [H.scale b, hd, norm_nonneg b]
  | succ n ih =>
    obtain ⟨hw, hn⟩ := ih (fun i hi => roundoff i (Nat.lt_succ_of_lt hi))
    let r := R (J (d n) + b)
    let e := d (n+1) - (d n - (1/4:ℝ) • r)
    have he : ‖e‖ ≤ δ := roundoff n (Nat.lt_succ_self _)
    have next : R (J (d (n+1)) + b) = step J R r + R (J e) := by
      unfold e step r
      simp only [map_sub, map_add, map_smul]
      module
    change ‖T r‖ ≤ _ at hw
    change ‖r‖ ≤ _ at hn
    have nonneg : 0 ≤ (239/240:ℝ)^n * ‖b‖ := by positivity
    rw [next, map_add, pow_succ]
    constructor
    · apply (norm_add_le _ _).trans
      linarith only [H.weighted_step r, (H.scaled_error e).2, he, hw]
    · apply (norm_add_le _ _).trans
      linarith only [H.nodal_step r, (H.scaled_error e).1, he, hn, hw, hd, nonneg]

theorem Bounds.reserve (H : Bounds J R T A) : Reserve J R := by
  intro j b hb d hz h
  have hn := target_nonneg j b
  have g := H.after_steps b d hz (target j b / (4 * 10^9)) (by positivity) (cap j) h
  linarith only [H.unscale (J (d (cap j)) + b), g.2, half_budget j b hb, hn]

theorem stability_and_reserve : Claim J R T A :=
  fun _ H => ⟨H.stable, H.reserve⟩

end SpectralA

namespace SpectralA
open Metric Filter
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {J R : E →ₗ[ℝ] E} {T : E →ₗ[ℝ] F} {A : F →ₗ[ℝ] F}
    {f : E → E} {s : E}

omit [NormedSpace ℝ E] in
theorem center (s : E) : s ∈ ballAt s :=
  mem_closedBall_self (by positivity)

omit [NormedSpace ℝ E] in
theorem inside {x : E} (hx : x ∈ ballAt s) : ‖x - s‖ ≤ 1 / 10^18 := by
  rwa [← dist_eq_norm, ← mem_closedBall]

theorem LocalData.remainder (L : LocalData f s J) {x y : E}
    (hx : x ∈ ballAt s) (hy : y ∈ ballAt s) :
    ‖f x - f y - J (x-y)‖ ≤ (1/10^12) * ‖x-y‖ := by
  have hc : Convex ℝ (ballAt s) := convex_closedBall _ _
  have g : ∀ a ∈ ballAt s, ‖fderiv ℝ f a - fderiv ℝ f s‖ ≤ (1:ℝ)/10^12 := by
    intro a ha
    have hg := hc.norm_image_sub_le_of_norm_fderiv_le L.second L.bound (center s) ha
    linarith only [hg, inside ha]
  rw [L.jacobian]
  exact hc.norm_image_sub_le_of_norm_fderiv_le' L.first g hy hx

theorem Bounds.small (H : Bounds J R T A) (L : LocalData f s J)
    {x : E} (hx : x ∈ ballAt s) : ‖f x‖ ≤ 1303 := by
  have jr : ‖J (x-s)‖ ≤ 7690 * ‖x-s‖ := by
    linarith only [H.unscale (J (x-s)), (H.scaled_error (x-s)).1]
  linarith only [norm_le_norm_sub_add (f x) (f s),
    norm_le_norm_sub_add (f x - f s) (J (x-s)), L.remainder hx (center s), jr, L.initial, inside hx]

/-- Comparison from any two local states, including a nonzero inexact step. -/
theorem Bounds.compare (H : Bounds J R T A) (L : LocalData f s J)
    {x y : E} (hx : x ∈ ballAt s) (hy : y ∈ ballAt s) (u v : E) :
    ‖u-v‖ ≤ 8 / 10^9 * ‖x-y‖ + 7690 * (‖J (u-x) + f x‖ + ‖J (v-y) + f y‖) := by
  have id : J (u-v) = ((J (u-x) + f x) - (J (v-y) + f y)) - (f x - f y - J (x-y)) := by
    simp only [map_sub]
    abel
  have lo := H.lower (u-v)
  rw [id] at lo
  linarith only [lo, norm_sub_le (J (u-x) + f x - (J (v-y) + f y)) (f x - f y - J (x-y)),
    norm_sub_le (J (u-x) + f x) (J (v-y) + f y), L.remainder hx hy, norm_nonneg (x-y)]

theorem Bounds.invariant (H : Bounds J R T A) (L : LocalData f s J)
    {x u : E} (hx : x ∈ ballAt s) (hu : ‖J (u-x) + f x‖ ≤ 1 / 10^31) :
    u ∈ ballAt s := by
  have p := H.compare L hx (center s) u s
  rw [sub_self, map_zero, zero_add] at p
  apply mem_closedBall.mpr
  rw [dist_eq_norm]
  linarith only [p, inside hx, L.initial, hu]

theorem Bounds.local_root [FiniteDimensional ℝ E] (H : Bounds J R T A)
    (L : LocalData f s J) : ∃! z ∈ ballAt s, f z = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let G (x : E) := x - (LinearEquiv.ofBijective J H.stable.1).symm (f x)
  have exact_step (x : E) : J (G x - x) + f x = 0 := by
    let B := LinearEquiv.ofBijective J H.stable.1
    have p : G x - x = -(B.symm (f x)) := by unfold G B; abel
    rw [p, map_neg]
    change -(B (B.symm (f x))) + f x = _
    rw [B.apply_symm_apply, neg_add_cancel]
  have maps : Set.MapsTo G (ballAt s) (ballAt s) := by
    intro x hx
    apply H.invariant L hx
    rw [exact_step, norm_zero]
    positivity
  let k : ℝ≥0 := ⟨8/10^9, by positivity⟩
  have ck : ContractingWith k (maps.restrict G (ballAt s) (ballAt s)) := by
    refine ⟨show (8:ℝ)/10^9 < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (G x.val) (G y.val) ≤ (8:ℝ)/10^9 * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    have p := H.compare L x.property y.property (G x.val) (G y.val)
    simpa only [exact_step, norm_zero, zero_add, mul_zero, add_zero] using p
  have complete : IsComplete (ballAt s) := isClosed_closedBall.isComplete
  obtain ⟨z,hz,hg,_⟩ := ContractingWith.exists_fixedPoint' complete maps ck (center s)
    (edist_ne_top _ _)
  have root := exact_step z
  rw [hg.eq, sub_self, map_zero, zero_add] at root
  refine ⟨z, ⟨hz,root⟩, ?_⟩
  rintro y ⟨hy,fy⟩
  have q := H.compare L hy hz y z
  rw [sub_self, sub_self, map_zero, fy, root, add_zero, norm_zero] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [q]))

theorem Bounds.level [FiniteDimensional ℝ E] (H : Bounds J R T A)
    (L : LocalData f s J) : ChordClaim f s J R := by
  refine ⟨H.local_root L, ?_⟩
  intro z hz hzero j v vs hv
  let η := (1:ℝ) / (10^31 * (2:ℝ)^j)
  have he : 0 ≤ η := by unfold η; positivity
  have he' : η ≤ 1 / 10^31 := by
    unfold η
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have eh : 8000 * η / (1 - 1/1000) = 8000000 * η / 999 := by ring
  have g (i : ℕ) (hi : i ≤ j) :
      v i ∈ ballAt s ∧ ‖v i - z‖ ≤ (1/1000:ℝ)^i * (1/10^18) + 8000 * η / (1 - 1/1000) := by
    induction i with
    | zero =>
      rw [vs, norm_sub_rev, pow_zero, eh]
      exact ⟨center s, by linarith only [inside hz, he]⟩
    | succ i ih =>
      have lt : i < j := hi
      obtain ⟨hin,hdist⟩ := ih lt.le
      have bound : ‖J (v (i+1) - v i) + f (v i)‖ ≤ η := by
        apply le_trans _ (show target j (f (v i)) ≤ η by exact min_le_left _ _)
        rcases hv i lt with good | ⟨d,hz',eq,err⟩
        · exact good
        · rw [eq]
          exact H.reserve j (f (v i)) (H.small L hin) d hz' err
      refine ⟨H.invariant L hin (bound.trans he'), ?_⟩
      have q := H.compare L hin hz (v (i+1)) z
      rw [sub_self, map_zero, hzero, add_zero, norm_zero] at q
      rw [pow_succ, eh]
      rw [eh] at hdist
      linarith only [q, bound, hdist, he, norm_nonneg (v i - z)]
  exact g j le_rfl

theorem budget_limit : Tendsto budget atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have r := (a.mul_const (1/10^18:ℝ)).add
    (((b.div_const (10^31:ℝ)).const_mul 8000).div_const (1 - 1/1000))
  simp only [zero_mul, zero_div, mul_zero, add_zero] at r
  apply r.congr
  intro n
  unfold budget
  rw [one_div_pow (2:ℝ), div_div, mul_comm ((2:ℝ)^n)]

end SpectralA


namespace SpectralA
open scoped RealInnerProductSpace

/-- A nonempty one-dimensional model with identity maps. -/
theorem identity_model : Bounds (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id
    LinearMap.id LinearMap.id := by
  constructor
  · intro x y
    rfl
  · intro x
    rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖x‖]
  · intro x
    rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖x‖]
  · intro x
    simp only [LinearMap.id_apply, sub_self, norm_zero]
    positivity
  · intro x
    simp only [LinearMap.id_apply, sub_self, norm_zero]
    positivity
  all_goals
    intro x
    simp only [LinearMap.id_apply]
    linarith only [norm_nonneg x]

/-- Distinguish the old threshold even at level one and at the zero boundary. -/
theorem mutation :
    let b := (1:ℝ) / 10^52
    ‖b‖ ≤ 1 / (10^31 * (2:ℝ)^1) ∧ ¬ ‖b‖ ≤ target 1 b ∧
    ‖(0:ℝ)‖ ≤ target 1 (0:ℝ) := by
  dsimp only
  rw [idle_iff, idle_iff]
  norm_num [Real.norm_eq_abs]

#check @stability_and_reserve
#print Claim
#print Bounds
#print Stable
#print Reserve
#print target
#print cap
#check @Bounds.weighted_step
#check @Bounds.after_steps
#check @Bounds.level
#print LocalData
#print ballAt
#print ChordClaim
#print Allowed
#print budget
#check budget_limit
#check @idle_iff
#check @idle_absolute
#check mutation
#print axioms identity_model
#print axioms mutation
#print axioms idle_iff
#print axioms idle_absolute
#print axioms Bounds.continuous
#print axioms Bounds.weighted_step
#print axioms Bounds.nodal_step
#print axioms Bounds.lower
#print axioms Bounds.stable
#print axioms Bounds.scaled_error
#print axioms decay
#print axioms half_budget
#print axioms Bounds.after_steps
#print axioms Bounds.reserve
#print axioms stability_and_reserve
#print axioms LocalData.remainder
#print axioms Bounds.small
#print axioms Bounds.compare
#print axioms Bounds.invariant
#print axioms Bounds.local_root
#print axioms Bounds.level
#print axioms budget_limit

end SpectralA

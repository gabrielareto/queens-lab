import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Real

/-! Bounds for a positive trial density. The two diagonal intervals are
represented by a single space (a disjoint union), separate from the cells.
All integrations here are actual Bochner integrals over positive measures.
See Certificado.md for the precise dependencies on the concrete projections. -/

namespace QueenCertificate
noncomputable section

def phi (x : ℝ) : ℝ := x * Real.log x

def D (x y : ℝ) : ℝ := phi x - x * Real.log y - x + y

theorem D_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ D x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [D, phi] using hy.le
  have H := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at H
  have h' := mul_le_mul_of_nonneg_right H h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at h'
  unfold D phi
  linarith only [h']

private def rem (a y t : ℝ) := (t-y)^2 / (2*a) - D t y

private lemma deriv_rem {a y t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (rem a y) ((t-y)/a - (log t - log y)) t := by
  have h := hasDerivAt_id' t
  have w := (((h.sub_const y).pow 2).div_const (2*a)).sub
    ((((h.mul (Real.hasDerivAt_log ht.ne')).sub (h.mul_const (log y))).sub h).add_const y)
  change HasDerivAt (rem a y) _ t at w
  convert w using 1
  norm_num
  field_simp
  ring

theorem D_upper {x y a : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    D x y ≤ (x-y)^2 / (2*a) := by
  have py : 0 < y := lt_of_lt_of_le ha hy
  have z : rem a y y = 0 := by simp [rem,D,phi]
  apply sub_nonneg.mp
  change 0 ≤ rem a y x
  rw [← z]
  rcases le_total y x with h | h
  · have H : MonotoneOn (rem a y) (Ici y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (t-y)/a - (log t - log y))
        (convex_Ici y)
      · intro t ht
        exact (deriv_rem ha (lt_of_lt_of_le py ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact (deriv_rem ha (lt_of_lt_of_le py (interior_subset ht))).hasDerivWithinAt
      · intro t ht
        have ty : y ≤ t := interior_subset ht
        have pt := lt_of_lt_of_le py ty
        have H := Real.log_le_sub_one_of_pos (div_pos pt py)
        rw [Real.log_div pt.ne' py.ne', ← div_self py.ne', ← sub_div] at H
        exact sub_nonneg.mpr (H.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ty) ha hy))
    exact H (mem_Ici.mpr le_rfl) h h
  · have H : AntitoneOn (rem a y) (Icc a y) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (t-y)/a - (log t - log y))
        (convex_Icc a y)
      · intro t ht
        exact (deriv_rem ha (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (deriv_rem ha (lt_of_lt_of_le ha (interior_subset ht).1)).hasDerivWithinAt
      · intro t ht
        obtain ⟨ta,ty⟩ := interior_subset ht
        have pt := lt_of_lt_of_le ha ta
        have H := Real.log_le_sub_one_of_pos (div_pos py pt)
        rw [Real.log_div py.ne' pt.ne', ← div_self pt.ne', ← sub_div] at H
        have HH := H.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ty) ha ta)
        rw [sub_div] at HH
        rw [sub_div]
        linarith only [HH]
    exact H ⟨hx,h⟩ ⟨hy,le_rfl⟩ h

section Model
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

/-- Integrability for the decomposition, with the trial function F unconstrained
by normalizations. The true density f may vanish. -/
structure Data (μ : Measure X) (F f : X → ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 < F x
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  intF : Integrable F μ
  intf : Integrable f μ
  entropy : Integrable (fun x => phi (f x)) μ
  pair : Integrable (fun x => f x * log (F x)) μ

theorem Data.intD {F f : X → ℝ} (h : Data μ F f) :
    Integrable (fun x => D (f x) (F x)) μ :=
  (((h.entropy.sub h.pair).sub h.intf).add h.intF)

theorem Data.split {F f : X → ℝ} (h : Data μ F f) :
    (∫ x, D (f x) (F x) ∂μ) = (∫ x, phi (f x) ∂μ) -
      (∫ x, f x * log (F x) ∂μ) - (∫ x, f x ∂μ) + ∫ x, F x ∂μ := by
  unfold D
  have h1 : Integrable (fun x => phi (f x) - f x * log (F x)) μ := h.entropy.sub h.pair
  have h2 : Integrable (fun x => phi (f x) - f x * log (F x) - f x) μ := h1.sub h.intf
  rw [integral_add h2 h.intF, integral_sub h1 h.intf, integral_sub h.entropy h.pair]

theorem Data.lower {F f : X → ℝ} (h : Data μ F f) :
    0 ≤ ∫ x, D (f x) (F x) ∂μ :=
  integral_nonneg_of_ae ((h.nonneg.and h.pos).mono fun _ hx => D_nonneg hx.1 hx.2)

theorem Data.upper {F f : X → ℝ} (h : Data μ F f)
    {a : ℝ} (ha : 0 < a) (hm : ∀ᵐ x ∂μ, a ≤ f x ∧ a ≤ F x)
    (hi : Integrable (fun x => (f x-F x)^2) μ) :
    (∫ x, D (f x) (F x) ∂μ) ≤ (∫ x, (f x-F x)^2 ∂μ)/(2*a) := by
  rw [← integral_div]
  exact integral_mono_ae h.intD (hi.div_const (2*a))
    (hm.mono fun _ hx => D_upper ha hx.1 hx.2)

/-- The space X carries the board, Y carries both diagonal intervals, L is
the dual pairing of the log multipliers with the prescribed marginals. -/
structure Balanced (μ : Measure X) (ν : Measure Y)
    (F : X → ℝ) (H : Y → ℝ) (L : ℝ) (f : X → ℝ) (h : Y → ℝ) : Prop where
  cells : Data μ F f
  slacks : Data ν H h
  mass : (∫ x, f x ∂μ) + (∫ y, h y ∂ν) = 3
  pairing : (∫ x, f x * log (F x) ∂μ) + (∫ y, h y * log (H y) ∂ν) = L

def cost (μ : Measure X) (ν : Measure Y) (f : X → ℝ) (h : Y → ℝ) :=
  3 + (∫ x, phi (f x) ∂μ) + (∫ y, phi (h y) ∂ν)

def dual (μ : Measure X) (ν : Measure Y) (F : X → ℝ) (H : Y → ℝ) (L : ℝ) :=
  6 + L - (∫ x, F x ∂μ) - (∫ y, H y ∂ν)

variable {F f : X → ℝ} {H h : Y → ℝ} {L : ℝ}

theorem gap_identity (v : Balanced μ ν F H L f h) :
    cost μ ν f h - dual μ ν F H L =
      (∫ x, D (f x) (F x) ∂μ) + (∫ y, D (h y) (H y) ∂ν) := by
  rw [v.cells.split, v.slacks.split]
  unfold cost dual
  linarith only [v.pairing, v.mass]

theorem weak_dual (v : Balanced μ ν F H L f h) :
    dual μ ν F H L ≤ cost μ ν f h := by
  apply sub_nonneg.mp
  rw [gap_identity v]
  exact add_nonneg v.cells.lower v.slacks.lower

/-- On the two diagonal intervals taken together the uncorrected residual p
has square integral 4*sp. For the image w of the cell correction, the
two projection contractions give the displayed inequality on its square. -/
theorem slack_sq (p w : Y → ℝ) {ep sr sp : ℝ}
    (hi : Integrable (fun y => (h y-H y)^2) ν)
    (hp : Integrable (fun y => p y^2) ν)
    (hw : Integrable (fun y => w y^2) ν)
    (herr : ∀ᵐ y ∂ν, h y - H y = -p y - w y)
    (Sp : (∫ y, p y^2 ∂ν) = 4*sp)
    (Sw : (∫ y, w y^2 ∂ν) ≤ 2*(2*sr-ep^2)) :
    (∫ y, (h y-H y)^2 ∂ν) ≤ 8*(sp+sr) := by
  have K : (∫ y, (h y-H y)^2 ∂ν) ≤ ∫ y, 2 * p y^2 + 2 * w y^2 ∂ν := by
    refine integral_mono_ae hi ((hp.const_mul 2).add (hw.const_mul 2)) ?_
    apply herr.mono
    intro y hy
    change (h y-H y)^2 ≤ 2 * p y^2 + 2 * w y^2
    rw [hy]
    nlinarith only [sq_nonneg (p y-w y)]
  rw [integral_add (hp.const_mul 2) (hw.const_mul 2), integral_const_mul,
    integral_const_mul, Sp] at K
  linarith only [K, Sw, sq_nonneg ep]

/-- Enclosure of the infimum over any feasible family. No attainment needed.
The analytic premises concern masses, testing, integrability, positivity,
the residual identities and the squared norm bounds from projection. -/
theorem enclosure {a b ep sr sp : ℝ} (p w : Y → ℝ)
    (feasible : (X → ℝ) → (Y → ℝ) → Prop)
    (hb : ∀ u v, feasible u v → Balanced μ ν F H L u v)
    (hfix : feasible f h)
    (ha : 0 < a) (hbf : 0 < b)
    (mf : ∀ᵐ x ∂μ, a ≤ f x ∧ a ≤ F x) (mh : ∀ᵐ y ∂ν, b ≤ h y ∧ b ≤ H y)
    (iF : Integrable (fun x => (f x-F x)^2) μ)
    (iH : Integrable (fun y => (h y-H y)^2) ν)
    (hp : Integrable (fun y => p y^2) ν)
    (hw : Integrable (fun y => w y^2) ν)
    (herr : ∀ᵐ y ∂ν, h y - H y = -p y - w y)
    (Sr : (∫ x, (f x-F x)^2 ∂μ) = 2*sr-ep^2)
    (Sp : (∫ y, p y^2 ∂ν) = 4*sp)
    (Sw : (∫ y, w y^2 ∂ν) ≤ 2*(2*sr-ep^2)) :
    let α := sInf {c | ∃ u v, feasible u v ∧ c = cost μ ν u v}
    dual μ ν F H L ≤ α ∧
    α ≤ dual μ ν F H L + ((2*sr-ep^2)/(2*a) + 4*(sp+sr)/b) := by
  let S : Set ℝ := {c | ∃ u v, feasible u v ∧ c = cost μ ν u v}
  have fe : cost μ ν f h ∈ S := ⟨f,h,hfix,rfl⟩
  have low : ∀ c ∈ S, dual μ ν F H L ≤ c := by
    rintro _ ⟨u,v,hu,rfl⟩
    exact weak_dual (hb _ _ hu)
  refine ⟨le_csInf ⟨_,fe⟩ low,(csInf_le ⟨_,low⟩ fe).trans ?_⟩
  have fit := hb _ _ hfix
  have ub := fit.cells.upper ha mf iF
  rw [Sr] at ub
  have vb := (fit.slacks.upper hbf mh iH).trans
    (div_le_div_of_nonneg_right (slack_sq p w iH hp hw herr Sp Sw) (by positivity))
  rw [show 8*(sp+sr)/(2*b)=4*(sp+sr)/b by field_simp; ring] at vb
  linarith only [gap_identity fit, ub, vb]

end Model

section Repair
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def correction (r : X → ℝ) (ep : ℝ) (x y : X) := -r x - r y + ep

private theorem mean_const (c : ℝ) : (∫ _ : X, c ∂μ) = c := by
  rw [integral_const,probReal_univ,one_smul]

private theorem mean_repair {r g : X → ℝ} {ep : ℝ} (ir : Integrable r μ)
    (er : (∫ t, r t ∂μ) = ep) (x : X) (ig : Integrable g μ)
    (eg : (∫ t, g t ∂μ) = 1+r x) :
    (∫ t, g t + correction r ep x t ∂μ) = 1 := by
  have i1 : Integrable (fun t => -r x-r t) μ := (integrable_const _).sub ir
  have i2 : Integrable (fun t => -r x-r t+ep) μ := i1.add (integrable_const _)
  unfold correction
  rw [integral_add ig i2,integral_add i1 (integrable_const _),
    integral_sub (integrable_const _) ir,mean_const,mean_const,er,eg]
  ring

/-- Symmetry of F is not required, only the stated two marginal equations. -/
theorem marginal_repair {r : X → ℝ} {ep : ℝ} (F : X → X → ℝ)
    (ir : Integrable r μ) (er : (∫ t, r t ∂μ) = ep)
    (irow : ∀ᵐ x ∂μ, Integrable (F x) μ)
    (icol : ∀ᵐ y ∂μ, Integrable (fun x => F x y) μ)
    (row : ∀ᵐ x ∂μ, (∫ y, F x y ∂μ) = 1+r x)
    (col : ∀ᵐ y ∂μ, (∫ x, F x y ∂μ) = 1+r y) :
    (∀ᵐ x ∂μ, (∫ y, F x y + correction r ep x y ∂μ) = 1) ∧
    (∀ᵐ y ∂μ, (∫ x, F x y + correction r ep x y ∂μ) = 1) := by
  constructor
  · exact (irow.and row).mono fun x hx => mean_repair ir er x hx.1 hx.2
  · apply (icol.and col).mono
    intro y hy
    have swap : ∀ x, correction r ep x y = correction r ep y x := by
      intro x
      unfold correction
      ring
    simp_rw [swap]
    exact mean_repair ir er y hy.1 hy.2

private theorem mean_square {r : X → ℝ} {ep sr : ℝ}
    (ir : Integrable r μ) (er : (∫ t, r t ∂μ) = ep)
    (i2 : Integrable (fun t => r t ^ 2) μ) (e2 : (∫ t, r t ^ 2 ∂μ) = sr)
    (x : X) : (∫ y, (correction r ep x y)^2 ∂μ) = r x^2 + (sr-ep^2) := by
  let c := 2*(r x-ep)
  let d := (r x-ep)^2
  have eq : ∀ y, (correction r ep x y)^2 = r y^2 + c*r y + d := by
    intro y
    unfold correction c d
    ring
  have i3 : Integrable (fun t => r t^2 + c*r t) μ := i2.add (ir.const_mul c)
  simp_rw [eq]
  rw [integral_add i3 (integrable_const d),integral_add i2 (ir.const_mul c),
    integral_const_mul,mean_const,er,e2]
  unfold c d
  ring

/-- Exact iterated square integral before applying Fubini. -/
theorem repair_square {r : X → ℝ} {ep sr : ℝ}
    (ir : Integrable r μ) (er : (∫ t, r t ∂μ) = ep)
    (i2 : Integrable (fun t => r t ^ 2) μ) (e2 : (∫ t, r t ^ 2 ∂μ) = sr) :
    (∫ x, ∫ y, (correction r ep x y)^2 ∂μ ∂μ) = 2*sr-ep^2 := by
  simp_rw [mean_square ir er i2 e2]
  rw [integral_add i2 (integrable_const _),mean_const,e2]
  ring

omit [MeasurableSpace X] in
theorem repair_sup {r : X → ℝ} {ep R : ℝ} {x y : X}
    (hx : |r x| ≤ R) (hy : |r y| ≤ R) :
    |correction r ep x y| ≤ 2*R+|ep| := by
  unfold correction
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_sub _ _).trans
  rw [abs_neg]
  linarith only [hx,hy]

end Repair

section Pushforward
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

/-- Sufficient inputs for the dual pairing. The two diagonal pullbacks of
the log multiplier are U and V. Their joint integral against f coincides
with the integral against the two projected densities rho. -/
theorem balanced_of_projections
    {F f : X → ℝ} {H h : Y → ℝ} (A B U V : X → ℝ) (rho : Y → ℝ) {ax : ℝ}
    (cells : Data μ F f) (slacks : Data ν H h)
    (prodF : ∀ᵐ x ∂μ, 0 < A x ∧ 0 < B x ∧ 0 < U x ∧ 0 < V x ∧
       F x = (A x * B x) * (U x * V x))
    (unit : (∫ x, f x ∂μ) = 1) (len : ν.real univ = 4)
    (proj : (∫ y, rho y ∂ν) = 2)
    (comp : ∀ᵐ y ∂ν, rho y + h y = 1)
    (iA : Integrable (fun x => f x * log (A x)) μ)
    (iB : Integrable (fun x => f x * log (B x)) μ)
    (iD : Integrable (fun x => f x * (log (U x) + log (V x))) μ)
    (ir : Integrable rho ν)
    (irH : Integrable (fun y => rho y * log (H y)) ν)
    (aA : (∫ x, f x * log (A x) ∂μ) = ax)
    (aB : (∫ x, f x * log (B x) ∂μ) = ax)
    (diag : (∫ x, f x * (log (U x) + log (V x)) ∂μ) =
      ∫ y, rho y * log (H y) ∂ν) :
    Balanced μ ν F H (2*ax + ∫ y, log (H y) ∂ν) f h := by
  refine ⟨cells,slacks,?_,?_⟩
  · have K : (∫ y, rho y + h y ∂ν) = ∫ _y, (1:ℝ) ∂ν := integral_congr_ae comp
    rw [integral_add ir slacks.intf,integral_const,len,smul_eq_mul] at K
    linarith only [unit,proj,K]
  · have R : (∫ x, f x * log (F x) ∂μ) =
        ∫ x, (f x * log (A x) + f x * log (B x)) +
          f x * (log (U x) + log (V x)) ∂μ := by
      refine integral_congr_ae (prodF.mono ?_)
      rintro x ⟨a,b,u,v,eq⟩
      change f x * log (F x) = _
      rw [eq, log_mul (mul_pos a b).ne' (mul_pos u v).ne',log_mul a.ne' b.ne',
        log_mul u.ne' v.ne']
      ring
    have iAB : Integrable (fun x => f x * log (A x) + f x * log (B x)) μ := iA.add iB
    rw [integral_add iAB iD,integral_add iA iB,aA,aB,diag] at R
    have T : (∫ y, rho y * log (H y) + h y * log (H y) ∂ν) =
        ∫ y, log (H y) ∂ν := by
      refine integral_congr_ae (comp.mono ?_)
      intro y eq
      change rho y * log (H y) + h y * log (H y) = log (H y)
      rw [← add_mul,eq,one_mul]
    rw [integral_add irH slacks.pair] at T
    linarith only [R,T]

/-- Pullbacks of w along x+y and x-y. Only their two pushforward tests
are needed: the signed test against the cell perturbation and a domination
on the squares coming from the uniform cell measure. -/
theorem projection_bound (delta u v : X → ℝ) (w : Y → ℝ)
    (ic : Integrable (fun x => delta x ^ 2) μ)
    (idg : Integrable (fun x => u x ^ 2 + v x ^ 2) μ)
    (ix : Integrable (fun x => delta x * (u x + v x)) μ)
    (test : (∫ x, delta x * (u x + v x) ∂μ) = ∫ y, w y ^ 2 ∂ν)
    (dom : (∫ x, u x ^ 2 + v x ^ 2 ∂μ) ≤ ∫ y, w y ^ 2 ∂ν) :
    (∫ y, w y ^ 2 ∂ν) ≤ 2 * ∫ x, delta x ^ 2 ∂μ := by
  have K : (∫ x, 2 * (delta x * (u x + v x)) ∂μ) ≤
      ∫ x, 2 * delta x ^ 2 + (u x ^ 2 + v x ^ 2) ∂μ := by
    refine integral_mono (ix.const_mul 2) ((ic.const_mul 2).add idg) ?_
    intro x
    change 2 * (delta x * (u x + v x)) ≤ 2 * delta x ^ 2 + (u x ^ 2 + v x ^ 2)
    nlinarith only [sq_nonneg (delta x-u x),sq_nonneg (delta x-v x)]
  rw [integral_add (ic.const_mul 2) idg,integral_const_mul,integral_const_mul,test] at K
  linarith only [K,dom]

theorem positive_repair {f F d a r : ℝ} (h : f = F+d)
    (err : |d| ≤ r) (lb : a+r ≤ F) : a ≤ f ∧ a ≤ F := by
  constructor
  · linarith only [(abs_le.mp err).1,lb,h]
  · linarith only [abs_nonneg d,err,lb]

end Pushforward

/-- The following six rational inequalities are external inputs, recomputed
from the witness by workA/Bridge.py. The error of the axial mean can be
discarded in this conversion because its square has a negative sign. -/
theorem decimal_bridge {α B ep sr sp a b : ℝ}
    (h : B ≤ α ∧ α ≤ B + ((2*sr-ep^2)/(2*a) + 4*(sp+sr)/b))
    (lo : 1944001022600001490779079686406436158440778695931192781093503 / 10^60 ≤ B)
    (hi : B ≤ 1944001022600001490779079686406436158440778695931192781093504 / 10^60)
    (amin : 77864572126 / 10^12 ≤ a) (bmin : 174053488930 / 10^12 ≤ b)
    (rmax : sr ≤ 1108240701320 / 10^60) (pmax : sp ≤ 13878050 / 10^60) :
    19440010226000014907790796864064361584407786959311927 / 10^52 ≤ α ∧
    α ≤ 19440010226000014907790796864064361584407786959708950 / 10^52 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) amin
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) bmin
  have A : (2*sr-ep^2)/(2*a) ≤ (2*(1108240701320 / 10^60))/(2*(77864572126 / 10^12)) := by
    refine le_trans (b := (2*(1108240701320 / 10^60))/(2*a)) ?_ ?_
    · exact div_le_div_of_nonneg_right
        ((sub_le_self _ (sq_nonneg ep)).trans (mul_le_mul_of_nonneg_left rmax (by norm_num)))
        (by positivity)
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left amin (by norm_num))
  have C : 4*(sp+sr)/b ≤
      4*(13878050 / 10^60+1108240701320 / 10^60)/(174053488930 / 10^12) := by
    refine le_trans (b := 4*(13878050 / 10^60+1108240701320 / 10^60)/b) ?_ ?_
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add pmax rmax) (by norm_num)) hb.le
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) bmin
  exact ⟨le_trans (by norm_num) (lo.trans h.1),
    (h.2.trans (add_le_add hi (add_le_add A C))).trans (by norm_num)⟩

/-- 46 digits after the decimal separator, hence 47 including the integer. -/
theorem decimal_prefix {α : ℝ}
    (h : 19440010226000014907790796864064361584407786959311927 / 10^52 ≤ α ∧
      α ≤ 19440010226000014907790796864064361584407786959708950 / 10^52) :
    19440010226000014907790796864064361584407786959 / 10^46 ≤ α ∧
    α < 19440010226000014907790796864064361584407786960 / 10^46 :=
  ⟨le_trans (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

end
end QueenCertificate

#print axioms QueenCertificate.enclosure
#print axioms QueenCertificate.marginal_repair
#print axioms QueenCertificate.repair_square
#print axioms QueenCertificate.repair_sup
#print axioms QueenCertificate.balanced_of_projections
#print axioms QueenCertificate.projection_bound
#print axioms QueenCertificate.positive_repair
#print axioms QueenCertificate.decimal_bridge
#print axioms QueenCertificate.decimal_prefix

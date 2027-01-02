import Cert
/- Stronger correction estimate. The inputs describe two copies of the
   diagonal interval. No identification of the abstract feasible family
   with the actual board, or proof of the moment generator, is assumed tacitly. -/
namespace Decimal129
open QueenCertificate MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

def digits : ℕ := 194400102260000149077907968640643615844077869593230107492567634699201175166418460701286627306834922594922011724503140696455606094
def U : ℝ := 99/10^132
def V : ℝ := 5/10^138
def e : ℝ := 1/10^68
def lo : ℝ := (1000*(digits:ℝ)+641)/10^131
def hi : ℝ := (1000*(digits:ℝ)+643)/10^131

theorem pointwise (x y z : ℝ) :
    (x+y+z)^2 ≤ (101/100)*x^2 + 202*(y^2+z^2) := by
  nlinarith only [sq_nonneg (x/10-10*(y+z)), sq_nonneg (y-z)]

/-- Bound the primitive of a centered residual by testing against a centered
indicator. R, U' and z(1-z) represent the inner product and two second moments. -/
theorem primitive_bound (r w : X → ℝ) {R U' z : ℝ}
    (ir : Integrable (fun x => r x ^ 2) μ)
    (iw : Integrable (fun x => w x ^ 2) μ)
    (it : Integrable (fun x => r x * w x) μ)
    (hr : (∫ x, r x ^ 2 ∂μ) = U')
    (hw : (∫ x, w x ^ 2 ∂μ) = z*(1-z))
    (ht : (∫ x, r x * w x ∂μ) = R) :
    R^2 ≤ z*(1-z)*U' := by
  have pos (s : ℝ) : 0 ≤ s^2*U' - (2*s)*R + z*(1-z) := by
    have h : 0 ≤ ∫ x, s^2 * (r x)^2 - (2*s)*(r x*w x) + (w x)^2 ∂μ :=
      integral_nonneg (fun x => by change 0 ≤ s^2 * (r x)^2 - (2*s)*(r x*w x) + (w x)^2; nlinarith only [sq_nonneg (s*r x-w x)])
    have isub : Integrable (fun x => s^2*r x^2-(2*s)*(r x*w x)) μ :=
      (ir.const_mul (s^2)).sub (it.const_mul (2*s))
    rw [integral_add isub iw,
      integral_sub (ir.const_mul (s^2)) (it.const_mul (2*s)),integral_const_mul,
      integral_const_mul,hr,ht,hw] at h
    exact h
  have up : 0 ≤ U' := hr ▸ (show (0:ℝ) ≤ ∫ x, r x^2 ∂μ from
    integral_nonneg (fun x => sq_nonneg _))
  rcases up.eq_or_lt with h|h
  · have zr : R = 0 := by
      by_contra hn
      have hh := pos ((z*(1-z)+1)/(2*R))
      rw [← h,mul_zero, mul_assoc (2:ℝ) _ R] at hh
      field_simp at hh
      nlinarith
    rw [zr,← h]; simp
  · have hh := pos (R/U')
    field_simp at hh
    nlinarith

theorem deficits {h H : Y → ℝ} (P Q T : Y → ℝ)
    (i : Integrable (fun y => (h y-H y)^2) ν)
    (ip : Integrable (fun y => P y^2) ν)
    (iq : Integrable (fun y => Q y^2) ν)
    (it : Integrable (fun y => T y^2) ν)
    (he : ∀ᵐ y ∂ν, h y-H y = P y + Q y + T y)
    (prim : (∫ y, P y^2 ∂ν) ≤ 2*U/3)
    (defect : (∫ y, Q y^2 ∂ν) ≤ 4*V)
    (mean : (∫ y, T y^2 ∂ν) ≤ 2*e^2) :
    (∫ y, (h y-H y)^2 ∂ν) ≤ 2*((101/300)*U + 202*(2*V+e^2)) := by
  have g : (∫ y, (h y-H y)^2 ∂ν) ≤
      ∫ y, (101/100:ℝ)*P y^2 + 202*(Q y^2+T y^2) ∂ν := by
    apply integral_mono_ae i ((ip.const_mul _).add ((iq.add it).const_mul _))
    apply he.mono
    intro y hy
    change (h y - H y)^2 ≤ (101/100:ℝ)*P y^2 + 202*(Q y^2 + T y^2)
    rw [hy]
    exact pointwise _ _ _
  have isu : Integrable (fun y => Q y^2+T y^2) ν := iq.add it
  rw [integral_add (ip.const_mul (101/100:ℝ)) (isu.const_mul (202:ℝ)),
    integral_const_mul,integral_const_mul,integral_add iq it] at g
  linarith only [g,prim,defect,mean]

def interval (c : ℝ) := lo ≤ c ∧ c < (1000*(digits:ℝ)+800)/10^131

lemma weak_gap :
    hi + U/(77/1000) + ((101/300)*U + 202*(2*V+e^2))/(173/1000) <
      (1000*(digits:ℝ)+800)/10^131 := by
  norm_num [hi,U,V,e,digits]

theorem transport {F f : X → ℝ} {H h : Y → ℝ} {L : ℝ}
    (P Q T : Y → ℝ) (feasible : (X → ℝ) → (Y → ℝ) → Prop)
    (hb : ∀ u v, feasible u v → Balanced μ ν F H L u v)
    (hfix : feasible f h)
    (cells : ∀ᵐ x ∂μ, 77/1000 ≤ f x ∧ 77/1000 ≤ F x)
    (slacks : ∀ᵐ y ∂ν, 173/1000 ≤ h y ∧ 173/1000 ≤ H y)
    (iF : Integrable (fun x => (f x-F x)^2) μ)
    (iH : Integrable (fun y => (h y-H y)^2) ν)
    (ip : Integrable (fun y => P y^2) ν)
    (iq : Integrable (fun y => Q y^2) ν)
    (it : Integrable (fun y => T y^2) ν)
    (he : ∀ᵐ y ∂ν, h y-H y = P y + Q y + T y)
    (prim : (∫ y, P y^2 ∂ν) ≤ 2*U/3)
    (defect : (∫ y, Q y^2 ∂ν) ≤ 4*V)
    (mean : (∫ y, T y^2 ∂ν) ≤ 2*e^2)
    (cell : (∫ x, (f x-F x)^2 ∂μ) ≤ 2*U)
    (db : lo ≤ dual μ ν F H L ∧ dual μ ν F H L ≤ hi) :
    interval (sInf {c | ∃ u v, feasible u v ∧ c = cost μ ν u v}) := by
  let S : Set ℝ := {c | ∃ u v, feasible u v ∧ c = cost μ ν u v}
  have fe : cost μ ν f h ∈ S := ⟨f,h,hfix,rfl⟩
  have low : ∀ c ∈ S, dual μ ν F H L ≤ c := by
    rintro _ ⟨u,v,hu,rfl⟩
    exact weak_dual (hb _ _ hu)
  have dd := deficits P Q T iH ip iq it he prim defect mean
  have ha : (0:ℝ) < 77/1000 := by norm_num
  have hb' : (0:ℝ) < 173/1000 := by norm_num
  have gap := weak_gap
  have mf := cells
  have mh := slacks
  have fit := hb _ _ hfix
  have top := (fit.cells.upper ha mf iF).trans
    (div_le_div_of_nonneg_right cell (by positivity))
  have side := (fit.slacks.upper hb' mh iH).trans
    (div_le_div_of_nonneg_right dd (by positivity))
  rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] at top side
  have lo' : lo ≤ lo := le_rfl
  refine ⟨lo'.trans (db.1.trans (le_csInf ⟨_,fe⟩ low)),
    lt_of_le_of_lt (csInf_le ⟨_,low⟩ fe) ?_⟩
  refine lt_of_le_of_lt ?_ gap
  have E := gap_identity fit
  rw [← sub_le_iff_le_add'] 
  linarith only [E,top,side,db.2]

theorem digits_correct {c : ℝ} (h : interval c) :
    ⌊c*10^128⌋ = (digits:ℤ) ∧ ⌊c*10^128 + 1/2⌋ = (digits:ℤ) + 1 := by
  obtain ⟨l,u⟩ := h
  rw [Int.floor_eq_iff,Int.floor_eq_iff]
  push_cast
  norm_num [digits,lo] at l u ⊢
  constructor <;> constructor <;> linarith

end
end Decimal129
#print axioms Decimal129.primitive_bound
#print axioms Decimal129.deficits
#print axioms Decimal129.transport
#print axioms Decimal129.digits_correct

module
public import Base

@[expose] public section

/- Apache-2.0. Module adaptation for the Simkin bounds. See SOURCES.md for origins and changes. -/
/- Adapted from A000170, Apache-2.0. See SOURCES.md. -/
-- Roughness.lean
section PartRoughness
/-! Adjacent-row roughness for the ordinary-board lift, using natural logs.
The board size is n+1. Both diagonal indices are shifted into [1,2n+1].
Index 0 and index 2n+2 are ghost labels with no incident cells. -/
namespace C2Lift
noncomputable section
open Real Finset

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hx.le
  calc
    _ ≤ _ := t
    _ = _ := by field_simp

lemma oneWay {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hxy : x ≤ y) (e : ℝ) :
    c^2 * ((y-x)^2/(x*y)) + 2*c*((e-(y-x))*(log y-log x)) ≤ e^2 := by
  have x0 : 0 < x := hc.trans_le hx
  have y0 : 0 < y := x0.trans_le hxy
  have vz : 0 ≤ log y - log x := sub_nonneg.mpr (Real.log_le_log x0 hxy)
  have vc : c*(log y-log x) ≤ y-x :=
    (mul_le_mul_of_nonneg_right hx vz).trans (tangent x0 y0)
  have vx : c*(y-x)/(x*y) ≤ log y-log x := by
    apply (div_le_iff₀ (mul_pos x0 y0)).mpr
    have H : y-x ≤ y*(log y-log x) := by linarith [tangent y0 x0]
    nlinarith only [mul_le_mul_of_nonneg_left H x0.le,
      mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hxy)]
  have t := mul_le_mul_of_nonneg_right vx (mul_nonneg hc.le (sub_nonneg.mpr hxy))
  have u := mul_le_mul_of_nonneg_right vc (mul_nonneg hc.le vz)
  rw [div_eq_mul_inv] at t ⊢
  linarith only [t, u, sq_nonneg (e-c*(log y-log x))]

theorem edge {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) (e : ℝ) :
    c^2 * ((y-x)^2/(x*y)) + 2*c*((e-(y-x))*(log y-log x)) ≤ e^2 := by
  rcases le_total x y with hxy | hyx
  · exact oneWay hc hx hxy e
  · have h := oneWay hc hy hyx (-e)
    rw [mul_comm y x, ← neg_sub y x, neg_sq] at h
    linarith only [h]

abbrev Board (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ
abbrev Family (n : ℕ) := Fin (n+1) → Fin (n+1) → ℕ
variable {n : ℕ}

def diff : Family n := fun i j => i.val + (n-j.val) + 1
def plus : Family n := fun i j => i.val + j.val + 1

structure Geometry (f : Family n) : Prop where
  bound : ∀ i j, f i j < 2*n+2
  shift : ∀ (i : Fin n) j, f i.succ j = f i.castSucc j + 1
  inj : ∀ i, Function.Injective (f i)

lemma diffGeom : Geometry (diff (n:=n)) := by
  constructor
  · intro i j; unfold diff; omega
  · intro i j; simp [diff]; omega
  · intro i j k h; unfold diff at h; exact Fin.ext (by omega)

lemma plusGeom : Geometry (plus (n:=n)) := by
  constructor
  · intro i j; unfold plus; omega
  · intro i j; simp [plus]; omega
  · intro i j k h; unfold plus at h; exact Fin.ext (by omega)

def load (P : Board n) (f : Family n) (k : ℕ) (i : Fin (n+1)) :=
  ∑ j, if f i j = k then P i j else 0

def Balanced (P : Board n) (f : Family n) (s : ℕ → ℝ) : Prop :=
  ∀ k ≤ 2*n+2, (∑ i, load P f k i) = 1-s k

def energy (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (2*n+2), (s (k+1)-s k)^2/(s k*s (k+1))

def dlog (s : ℕ → ℝ) (k : ℕ) := log (s (k+1))-log (s k)
def dp (P : Board n) (i : Fin n) (j : Fin (n+1)) := P i.succ j - P i.castSucc j
def boundary (P : Board n) (f : Family n) (k : ℕ) :=
  load P f k (Fin.last n) - load P f (k+1) 0

lemma loadBound {P : Board n} {f : Family n} {B : ℝ}
    (G : Geometry f) (p : ∀ i j, 0 < P i j) (b : ∀ i j, P i j ≤ B)
    (k : ℕ) (i : Fin (n+1)) : 0 ≤ load P f k i ∧ load P f k i ≤ B := by
  unfold load
  by_cases h : ∃ j, f i j = k
  · obtain ⟨j,h⟩ := h
    rw [sum_eq_single j, if_pos h]
    · exact ⟨(p i j).le,b i j⟩
    · intro a _ ha; exact if_neg (fun h' => ha (G.inj i (h'.trans h.symm)))
    · simp
  · have no : ∀ j, f i j ≠ k := fun j e => h ⟨j,e⟩
    simp [no, (p i 0).le.trans (b i 0)]

lemma splitLoad {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (G : Geometry f) (h : Balanced P f s) (k : ℕ) (hk : k < 2*n+2) :
    (∑ i : Fin n, ∑ j, if f i.castSucc j = k then dp P i j else 0) =
      boundary P f k - (s (k+1)-s k) := by
  have hh (i : Fin n) :
      (∑ j, if f i.castSucc j = k then dp P i j else 0) =
        load P f (k+1) i.succ - load P f k i.castSucc := by
    unfold load
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [G.shift]
    by_cases hj : f i.castSucc j = k <;> simp [dp,hj]
  have h0 := h k hk.le
  have h1 := h (k+1) (by omega)
  rw [Fin.sum_univ_castSucc] at h0
  rw [Fin.sum_univ_succ] at h1
  simp only [hh,sum_sub_distrib,boundary]
  linarith only [h0,h1]

def paired (P : Board n) (f : Family n) (s : ℕ → ℝ) :=
  ∑ i : Fin n, ∑ j, dp P i j * dlog s (f i.castSucc j)

lemma collect {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (G : Geometry f) (h : Balanced P f s) :
    paired P f s = ∑ k ∈ range (2*n+2),
      (boundary P f k - (s (k+1)-s k)) * dlog s k := by
  let t (i : Fin n) (j : Fin (n+1)) (k : ℕ) :=
    (if f i.castSucc j = k then dp P i j else 0) * dlog s k
  have hh (i : Fin n) (j : Fin (n+1)) :
      dp P i j * dlog s (f i.castSucc j) = ∑ k ∈ range (2*n+2), t i j k := by
    simp [t, ite_mul, sum_ite_eq, G.bound]
  have hr (i : Fin n) : (∑ j, dp P i j * dlog s (f i.castSucc j)) =
      ∑ k ∈ range (2*n+2), ∑ j, t i j k := by
    simp only [hh]
    rw [sum_comm]
  unfold paired
  simp only [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← splitLoad G h k (mem_range.mp hk)]
  simp only [sum_mul,t]

lemma familyBound {P : Board n} {f : Family n} {s : ℕ → ℝ} {B c : ℝ}
    (G : Geometry f) (h : Balanced P f s) (p : ∀ i j, 0 < P i j)
    (b : ∀ i j, P i j ≤ B) (hc : 0 < c) (hs : ∀ k ≤ 2*n+2, c ≤ s k) :
    c^2 * energy n s + 2*c*paired P f s ≤ (2*(n:ℝ)+2)*B^2 := by
  rw [collect G h]
  unfold energy
  rw [mul_sum, mul_sum, ←sum_add_distrib]
  calc
    _ ≤ ∑ _k ∈ range (2*n+2), B^2 := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      refine (edge hc (hs k hk'.le) (hs (k+1) (by omega)) (boundary P f k)).trans ?_
      have a := loadBound G p b k (Fin.last n)
      have z := loadBound G p b (k+1) 0
      unfold boundary
      exact sq_le_sq' (by linarith) (by linarith)
    _ = _ := by simp

lemma rowPair {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ}
    (p : ∀ i j, 0 < P i j) (r : ∀ i, ∑ j, P i j = 1)
    (h : ∀ i j, log (P i j) = a i + b j + log (s (diff i j)) + log (t (plus i j)))
    (i : Fin n) :
    0 ≤ (∑ j, dp P i j * dlog s (diff i.castSucc j)) +
      (∑ j, dp P i j * dlog t (plus i.castSucc j)) := by
  have H (j : Fin (n+1)) :
      0 ≤ dp P i j * dlog s (diff i.castSucc j) +
          dp P i j * dlog t (plus i.castSucc j) +
          dp P i j * (a i.succ - a i.castSucc) := by
    have nonneg : 0 ≤ dp P i j * (log (P i.succ j) - log (P i.castSucc j)) := by
      unfold dp
      rcases le_total (P i.castSucc j) (P i.succ j) with l | l
      · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (Real.log_le_log (p _ _) l))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (Real.log_le_log (p _ _) l))
    rw [h, h, diffGeom.shift, plusGeom.shift] at nonneg
    unfold dlog
    linarith only [nonneg]
  have z : ∑ j, dp P i j = 0 := by simp [dp, sum_sub_distrib, r]
  have hs := sum_nonneg (s:=univ) (fun j _ => H j)
  rw [sum_add_distrib, sum_add_distrib, ←sum_mul,z,zero_mul,add_zero] at hs
  exact hs

/-- Adjacent-row roughness. B is a per-cell upper bound.
    Both ghost slacks are 1 by the two balance equations. -/
theorem roughness {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ} {B c : ℝ}
    (r : ∀ i, ∑ j, P i j = 1)
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (h : ∀ i j, P i j = Real.exp (a i + b j) * s (diff i j) * t (plus i j))
    (cap : ∀ i j, P i j ≤ B) (hc : 0 < c)
    (ls : ∀ k ≤ 2*n+2, c ≤ s k) (lt : ∀ k ≤ 2*n+2, c ≤ t k) :
    c^2 * (energy n s + energy n t) ≤ 4*((n:ℝ)+1)*B^2 := by
  have s0 (i j : Fin (n+1)) : 0 < s (diff i j) := hc.trans_le (ls _ (diffGeom.bound i j).le)
  have t0 (i j : Fin (n+1)) : 0 < t (plus i j) := hc.trans_le (lt _ (plusGeom.bound i j).le)
  have p (i j : Fin (n+1)) : 0 < P i j := by
    rw [h]
    exact mul_pos (mul_pos (exp_pos _) (s0 i j)) (t0 i j)
  have l (i j : Fin (n+1)) :
      log (P i j) = a i + b j + log (s (diff i j)) + log (t (plus i j)) := by
    rw [h,Real.log_mul (mul_pos (exp_pos _) (s0 i j)).ne' (t0 i j).ne',
        Real.log_mul (exp_pos _).ne' (s0 i j).ne',Real.log_exp]
  have R : 0 ≤ paired P diff s + paired P plus t := by
    unfold paired
    rw [←sum_add_distrib]
    exact sum_nonneg fun i _ => rowPair p r l i
  have us := familyBound diffGeom hs p cap hc ls
  have ut := familyBound plusGeom ht p cap hc lt
  linarith only [us,ut,mul_nonneg hc.le R]

end
end C2Lift
end PartRoughness

-- LiftCost.lean
section PartLiftCost
/-! The C2 arithmetic lift, in four-child coordinates.
The difference of the trial contributions is expressed in parent coordinates.
No bijection to a separately indexed fine board is assumed or proved here. -/
namespace C2Lift
noncomputable section
open Real Finset
variable {n : ℕ}

def share (p x y : ℝ) := p/2 * (((x+y)/2)/x)

def childExcess (p : ℝ) (s t : ℕ → ℝ) (d a : ℕ) :=
  share p (t a) (t (a-1)) + share p (s d) (s (d-1)) +
  share p (s d) (s (d+1)) + share p (t a) (t (a+1)) - 2*p

def fourMass (P : Board n) (s t : ℕ → ℝ) :=
  ∑ i, ∑ j, childExcess (P i j) s t (diff i j) (plus i j)

def drift (s : ℕ → ℝ) (k : ℕ) :=
  (s (k+1)-s k)/(s k) + (s (k-1)-s k)/(s k)

lemma splitChild (p : ℝ) (s t : ℕ → ℝ) (d a : ℕ) (hd : 0 < s d) (ha : 0 < t a) :
    4 * childExcess p s t d a = p * drift s d + p * drift t a := by
  unfold childExcess share drift
  field_simp
  ring

lemma gather {P : Board n} {f : Family n} {s : ℕ → ℝ} (h : Balanced P f s)
    (o : ℕ) (ho : o ≤ 1) (u : ℕ → ℝ)
    (hf : ∀ i j, o ≤ f i j ∧ f i j < 2*n+2) :
    (∑ i, ∑ j, P i j * u (f i j-o)) =
      ∑ k ∈ range (2*n+2), (1-s (k+o)) * u k := by
  let z (i j : Fin (n+1)) (k : ℕ) :=
    (if f i j = k+o then P i j else 0)*u k
  have hh (i j : Fin (n+1)) :
      P i j * u (f i j-o) = ∑ k ∈ range (2*n+2), z i j k := by
    obtain ⟨hl,hu⟩ := hf i j
    rw [sum_eq_single (f i j-o)]
    · simp [z,Nat.sub_add_cancel hl]
    · intro k _ hne
      have ne : f i j ≠ k+o := by omega
      simp [z,ne]
    · intro no
      exact False.elim (no (mem_range.mpr (by omega)))
  have hr (i : Fin (n+1)) : (∑ j, P i j * u (f i j-o)) =
      ∑ k ∈ range (2*n+2), ∑ j, z i j k := by
    simp only [hh]
    rw [sum_comm]
  simp only [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [← h (k+o) (by omega)]
  simp only [sum_mul,z,load]

lemma familyMass {P : Board n} {f : Family n} {s : ℕ → ℝ} (h : Balanced P f s)
    (hf : ∀ i j, 1 ≤ f i j ∧ f i j < 2*n+2)
    (hs : ∀ k ≤ 2*n+2, 0 < s k) :
    (∑ i, ∑ j, P i j * drift s (f i j)) = energy n s := by
  have R := gather h 0 (by decide) (fun k => (s (k+1)-s k)/(s k))
    (fun i j => ⟨Nat.zero_le _,(hf i j).2⟩)
  have L := gather h 1 (by decide) (fun k => (s k - s (k+1))/(s (k+1))) hf
  have down (i j : Fin (n+1)) : f i j-1+1=f i j := Nat.sub_add_cancel (hf i j).1
  simp only [Nat.sub_zero,Nat.add_zero] at R
  simp only [down] at L
  simp only [drift,mul_add,sum_add_distrib]
  rw [R,L,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have h0 := mem_range.mp hk
  have x := hs k h0.le
  have y := hs (k+1) (by omega)
  field_simp
  ring

theorem massIdentity {P : Board n} {s t : ℕ → ℝ}
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (ls : ∀ k ≤ 2*n+2, 0 < s k) (lt : ∀ k ≤ 2*n+2, 0 < t k) :
    4 * fourMass P s t = energy n s + energy n t := by
  have hd (i j : Fin (n+1)) : 1 ≤ diff i j ∧ diff i j < 2*n+2 :=
    ⟨by unfold diff; omega,diffGeom.bound i j⟩
  have ha (i j : Fin (n+1)) : 1 ≤ plus i j ∧ plus i j < 2*n+2 :=
    ⟨by unfold plus; omega,plusGeom.bound i j⟩
  have hc (i j : Fin (n+1)) := splitChild (P i j) s t (diff i j) (plus i j)
    (ls _ (hd i j).2.le) (lt _ (ha i j).2.le)
  unfold fourMass
  simp only [mul_sum,hc,sum_add_distrib]
  rw [familyMass hs hd ls,familyMass ht ha lt]

def penalty (x : ℝ) := x-1-log x

/-- Even and odd fine terms minus two copies of the parent terms.
    The included first index is a ghost, with zero cost. -/
def slackExcess (n : ℕ) (s : ℕ → ℝ) :=
  (∑ k ∈ range (2*n+2), (penalty (s k) + penalty ((s k + s (k+1))/2))) -
    2 * ∑ k ∈ range (2*n+2), penalty (s k)

lemma midpointPenalty {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    penalty ((x+y)/2) ≤ (penalty x + penalty y)/2 := by
  have hm : 0 < (x+y)/2 := by positivity
  have h := tangent hm hx
  have k := tangent hm hy
  have u : log x + log y - 2*log ((x+y)/2) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hm
    linarith only [h,k]
  unfold penalty
  linarith only [u]

lemma slackBound {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (h : Balanced P f s) (hf : ∀ i j, 1 ≤ f i j ∧ f i j < 2*n+2)
    (hs : ∀ k ≤ 2*n+2, 0 < s k) : slackExcess n s ≤ 0 := by
  have endPt (k : ℕ) (hk : k=0 ∨ k=2*n+2) : s k = 1 := by
    have ne (i j : Fin (n+1)) : f i j ≠ k := by
      obtain ⟨hl,hu⟩ := hf i j
      omega
    have h0 := h k (by omega)
    simp only [load,ne,if_false,sum_const_zero] at h0
    linarith only [h0]
  have z := Finset.sum_range_sub (fun k => penalty (s k)) (2*n+2)
  rw [endPt (2*n+2) (Or.inr rfl),endPt 0 (Or.inl rfl),sub_self] at z
  have H (k : ℕ) (hk : k ∈ range (2*n+2)) :
      2 * (penalty (s k) + penalty ((s k+s (k+1))/2)) ≤
      4 * penalty (s k) + (penalty (s (k+1))-penalty (s k)) := by
    have hu := mem_range.mp hk
    linarith only [midpointPenalty (hs k hu.le) (hs (k+1) (by omega))]
  have Z := sum_le_sum H
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,z] at Z
  unfold slackExcess
  rw [sum_add_distrib]
  linarith only [Z]

def trialExcess (P : Board n) (s t : ℕ → ℝ) :=
  fourMass P s t + slackExcess n s + slackExcess n t

theorem quarterEnergy {P : Board n} {s t : ℕ → ℝ}
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (ls : ∀ k ≤ 2*n+2, 0 < s k) (lt : ∀ k ≤ 2*n+2, 0 < t k) :
    trialExcess P s t ≤ (energy n s + energy n t)/4 := by
  have hd (i j : Fin (n+1)) : 1 ≤ diff i j ∧ diff i j < 2*n+2 :=
    ⟨by unfold diff; omega,diffGeom.bound i j⟩
  have ha (i j : Fin (n+1)) : 1 ≤ plus i j ∧ plus i j < 2*n+2 :=
    ⟨by unfold plus; omega,plusGeom.bound i j⟩
  unfold trialExcess
  linarith only [massIdentity hs ht ls lt,slackBound hs hd ls,slackBound ht ha lt]

/-- At side length N=n+1, the excess is at most N B²/c².
For B=C/N this equals C²/(N c²). -/
theorem liftBound {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ} {B c : ℝ}
    (r : ∀ i, ∑ j, P i j = 1)
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (h : ∀ i j, P i j = Real.exp (a i + b j) * s (diff i j) * t (plus i j))
    (cap : ∀ i j, P i j ≤ B) (hc : 0 < c)
    (ls : ∀ k ≤ 2*n+2, c ≤ s k) (lt : ∀ k ≤ 2*n+2, c ≤ t k) :
    c^2 * trialExcess P s t ≤ ((n:ℝ)+1)*B^2 := by
  have hq := quarterEnergy hs ht (fun k hk => hc.trans_le (ls k hk))
    (fun k hk => hc.trans_le (lt k hk))
  have hr := roughness r hs ht h cap hc ls lt
  linarith only [hr,mul_le_mul_of_nonneg_left hq (sq_nonneg c)]

end
end C2Lift
end PartLiftCost

noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 Filter Topology C2Lift CloitreSharp

/-- N = n+1. The last inequality is the variational part of board doubling. -/
def Trial (n : ℕ) (C c cost : ℝ) : Prop :=
  ∃ (P : Board n) (s t : ℕ → ℝ) (r z : Fin (n+1) → ℝ),
    (∀ i, ∑ j, P i j = 1) ∧ Balanced P diff s ∧ Balanced P C2Lift.plus t ∧
    (∀ i j, P i j = Real.exp (r i + z j) * s (diff i j) * t (C2Lift.plus i j)) ∧
    (∀ i j, P i j ≤ C / ((n:ℝ)+1)) ∧
    (∀ k ≤ 2*n+2, c ≤ s k) ∧ (∀ k ≤ 2*n+2, c ≤ t k) ∧
    cost ≤ trialExcess P s t

theorem Trial.bound {n : ℕ} {C c cost : ℝ} (h : Trial n C c cost) (hc : 0 < c) :
    cost ≤ (C^2 / c^2) / ((n:ℝ)+1) := by
  obtain ⟨P,s,t,r,z,row,ds,dt,fac,cap,ls,lt,ineq⟩ := h
  have e := liftBound row ds dt fac cap hc ls lt
  have hn : (0:ℝ) < n+1 := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  calc
    _ ≤ ((n:ℝ)+1) * (C / ((n:ℝ)+1))^2 := by
      linarith only [e,mul_le_mul_of_nonneg_left ineq (sq_nonneg c)]
    _ = _ := by field_simp

end Cloitre
end
-- LiftDefs.lean
section PartLiftDefs
/-! Variational coordinates with a unit ghost at each end of a diagonal family. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def toLogs (a b : Fin n → ℝ) (s t : ℕ → ℝ) : Label n → ℝ
  | .inl (.inl i) => a i
  | .inl (.inr j) => b j
  | .inr (.inl k) => log (s (k.val+1))
  | .inr (.inr k) => log (t (k.val+1))

def slackSeq (x : Fin (2*n-1) → ℝ) (k : ℕ) :=
  if h : 0 < k ∧ k < 2*n then exp (x ⟨k-1, by omega⟩) else 1

def halves (s : ℕ → ℝ) (k : ℕ) :=
  if k % 2 = 0 then s (k/2) else (s (k/2) + s (k/2+1))/2

def doubleAxis (a : Fin n → ℝ) (i : Fin (2*n)) := a ⟨i.val/2, by omega⟩

def penSum (n : ℕ) (s : ℕ → ℝ) :=
  ∑ k ∈ range (2*n), C2Lift.penalty (s k)

def mass (x : Label n → ℝ) :=
  ∑ i, ∑ j, prices x (labels (i,j))

def entries (x : Label n → ℝ) (i j : Fin n) := prices x (labels (i,j))


end QD.Queens.StartFit
end
end PartLiftDefs

-- DoubleCost.lean
section PartDoubleCost
/-! Translate a genuine full-board potential to the arithmetic lift.
The zero-index ghost contributes no penalty. Pairing the fine indices
accounts for both the old slacks and their consecutive midpoints. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private lemma family_cost (hn : 0 < n) (s : ℕ → ℝ) (s0 : s 0 = 1) :
    penSum n s = (∑ i : Fin (2*n-1), s (i.val+1)) - (2*(n:ℝ)-1) -
      ∑ i : Fin (2*n-1), log (s (i.val+1)) := by
  have one : 1 ≤ 2*n := by omega
  have e := sum_range_succ' (fun k => C2Lift.penalty (s k)) (2*n-1)
  rw [Nat.sub_add_cancel one, s0, ← Fin.sum_univ_eq_sum_range
    (fun k => C2Lift.penalty (s (k+1))) (2*n-1)] at e
  unfold penSum
  rw [e]
  simp only [C2Lift.penalty,sub_self,log_one,add_zero,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_sub one,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

theorem cost_form (hn : 0 < n) (a b : Fin n → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (s0 : s 0 = 1) (t0 : t 0 = 1) :
    reduced n (toLogs a b s t) = mass (toLogs a b s t) + penSum n s + penSum n t -
      (∑ i, a i) - (∑ j, b j) - n := by
  rw [family_cost hn s s0,family_cost hn t t0]
  unfold reduced objective mass
  rw [cells]
  simp only [Diag,Label,Fintype.sum_sum_type,toLogs,Real.exp_log (hs _),Real.exp_log (ht _)]
  ring

private lemma split_even_odd (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ,sum_range_succ,
      ih,sum_range_succ,add_assoc]

theorem double_pen (n : ℕ) (s : ℕ → ℝ) :
    penSum (2*(n+1)) (halves s) - 2*penSum (n+1) s = C2Lift.slackExcess n s := by
  unfold penSum C2Lift.slackExcess
  rw [split_even_odd,show 2*(n+1) = 2*n+2 by omega]
  have even (i : ℕ) : halves s (2*i) = s i := by
    rw [halves,if_pos (by omega),show 2*i/2=i by omega]
  have odd (i : ℕ) : halves s (2*i+1) = (s i + s (i+1))/2 := by
    rw [halves,if_neg (by omega),show (2*i+1)/2=i by omega]
  simp only [even,odd]

theorem double_sum (a : Fin n → ℝ) :
    (∑ i, doubleAxis a i) = 2*∑ i, a i := by
  rw [sum_fin_eq_sum_range,split_even_odd,sum_fin_eq_sum_range a,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [dif_pos (show 2*i < 2*n by omega),dif_pos (show 2*i+1 < 2*n by omega),
    dif_pos h,two_mul (a ⟨i,h⟩)]
  congr 1 <;> unfold doubleAxis <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega
end QD.Queens.StartFit
end
end PartDoubleCost

-- DoubleCell.lean
section PartDoubleCell
/-! Pair the fine-board indices with one parent index and a bit. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def index2 (i : Fin n) (k : Fin 2) : Fin (2*n) := ⟨2*i.val+k.val, by omega⟩

theorem pair_sum (u : Fin (2*n) → ℝ) :
    ∑ l, u l = ∑ i, (u (index2 i 0) + u (index2 i 1)) := by
  let f : Fin n × Fin 2 → Fin (2*n) := fun p => index2 p.1 p.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,k⟩ ⟨j,l⟩ eq
      simp only [f,index2,Fin.mk.injEq] at eq
      exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
    · intro l
      refine ⟨(⟨l.val/2, by omega⟩,⟨l.val%2, by omega⟩),?_⟩
      apply Fin.ext
      simp only [f,index2]
      omega
  rw [← Fintype.sum_bijective f bij (fun p => u (f p)) u (fun _ => rfl),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,f]

theorem doubleIndex (a : Fin n → ℝ) (i : Fin n) (k : Fin 2) :
    doubleAxis a (index2 i k) = a i := by
  unfold doubleAxis
  congr 1
  apply Fin.ext
  simp only [index2]
  omega

end QD.Queens.StartFit
end
end PartDoubleCell

-- DoubleMass.lean
section PartDoubleMass
/-! The four actual fine cells have one displaced diagonal apiece.
Their total excess is the arithmetic lift from LiftCost. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private theorem half_pos {s : ℕ → ℝ} (h : ∀ k, 0 < s k) (k : ℕ) :
    0 < halves s k := by
  unfold halves
  split
  · exact h _
  · exact div_pos (add_pos (h _) (h _)) (by norm_num)

private theorem half_center (s : ℕ → ℝ) (k : ℕ) : halves s (2*k) = s k := by
  rw [halves, if_pos (by omega), show 2*k/2 = k by omega]

private theorem half_low (s : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    halves s (2*k-1) = (s k + s (k-1))/2 := by
  rw [halves, if_neg (by omega), show (2*k-1)/2 = k-1 by omega,
    Nat.sub_add_cancel hk,add_comm]

private theorem half_high (s : ℕ → ℝ) (k : ℕ) :
    halves s (2*k+1) = (s k + s (k+1))/2 := by
  rw [halves, if_neg (by omega), show (2*k+1)/2 = k by omega]

theorem cell_formula (a b : Fin n → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (i j : Fin n) :
    prices (toLogs a b s t) (labels (i,j)) =
      exp (a i + b j) * s ((diff (i,j)).val+1) * t ((plus (i,j)).val+1) / n := by
  rw [prices,along_xy, exp_add,exp_add]
  simp only [rowTag,colTag,toLogs,exp_log (ht _),exp_log (hs _)]

private theorem mass_lemma {N u v v₁ v₂ w w₁ w₂ : ℝ} (hN : 0 < N)
    (hv : 0 < v) (hw : 0 < w) :
    (u*v*((w+w₁)/2)/(2*N) + u*((v+v₁)/2)*w/(2*N)) +
      (u*((v+v₂)/2)*w/(2*N) + u*v*((w+w₂)/2)/(2*N)) - 2*(u*v*w/N) =
    C2Lift.share (u*v*w/N) w w₁ + C2Lift.share (u*v*w/N) v v₁ +
      C2Lift.share (u*v*w/N) v v₂ + C2Lift.share (u*v*w/N) w w₂ - 2*(u*v*w/N) := by
  unfold C2Lift.share
  field_simp
  ring

theorem double_cell (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (i j : Fin (n+1)) :
    let p := entries (toLogs a b s t) i j
    let W := entries (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t))
    (W (index2 i 0) (index2 j 0) + W (index2 i 0) (index2 j 1)) +
      (W (index2 i 1) (index2 j 0) + W (index2 i 1) (index2 j 1)) - 2*p =
        C2Lift.childExcess p s t (C2Lift.diff i j) (C2Lift.plus i j) := by
  let d := C2Lift.diff i j
  let z := C2Lift.plus i j
  have hd : 0 < d := by unfold d C2Lift.diff; omega
  have hz : 0 < z := by unfold z C2Lift.plus; omega
  have d0 : (diff (i,j)).val+1 = d := by simp only [diff,d,C2Lift.diff];omega
  have z0 : (plus (i,j)).val+1 = z := rfl
  have d00 : (diff (index2 i 0,index2 j 0)).val+1 = 2*d := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d01 : (diff (index2 i 0,index2 j 1)).val+1 = 2*d-1 := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d10 : (diff (index2 i 1,index2 j 0)).val+1 = 2*d+1 := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d11 : (diff (index2 i 1,index2 j 1)).val+1 = 2*d := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have z00 : (plus (index2 i 0,index2 j 0)).val+1 = 2*z-1 := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z01 : (plus (index2 i 0,index2 j 1)).val+1 = 2*z := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z10 : (plus (index2 i 1,index2 j 0)).val+1 = 2*z := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z11 : (plus (index2 i 1,index2 j 1)).val+1 = 2*z+1 := by
    simp [plus,index2,z,C2Lift.plus]; omega
  simp only [entries,cell_formula a b s t hs ht,
    cell_formula (doubleAxis a) (doubleAxis b) (halves s) (halves t) (half_pos hs) (half_pos ht),
    doubleIndex,d0,z0,d00,d01,d10,d11,z00,z01,z10,z11,
    half_low s d hd,half_low t z hz,half_high,half_center,Nat.cast_mul,Nat.cast_ofNat,
    C2Lift.childExcess]
  exact mass_lemma (by positivity) (hs d) (ht z)

theorem double_mass (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) :
    mass (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t)) -
      2*mass (toLogs a b s t) = C2Lift.fourMass (entries (toLogs a b s t)) s t := by
  unfold mass C2Lift.fourMass
  rw [pair_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sum, pair_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => double_cell a b s t hs ht i j

end QD.Queens.StartFit
end
end PartDoubleMass

-- FitTrial.lean
section PartFitTrial
/-! Translate full-board balance to the shifted family indices of
the duplication estimate, including both ghost endpoints. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

private theorem trial_balanced (x : Label (n+1) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x))
    (p : Fin (2*(n+1)-1) → Diag (n+1)) (f : C2Lift.Family n)
    (rangef : ∀ i j, 0 < f i j ∧ f i j < 2*(n+1))
    (hit : ∀ i j k, Sum.inr (p k) ∈ labels (i,j) ↔ f i j = k.val + 1) :
    C2Lift.Balanced (entries x) f (slackSeq (n:=n+1) (fun k => x (.inr (p k)))) := by
  intro k _
  unfold slackSeq
  split
  next h =>
    let l : Fin (2*(n+1)-1) := ⟨k-1, by omega⟩
    have H := bal (.inr (p l))
    have index : l.val + 1 = k := by unfold l; simp; omega
    rw [load_xy] at H
    simp only [hit, index,slacks] at H
    exact eq_sub_of_add_eq' H
  next h =>
    have ne (i j) : f i j ≠ k := fun e => h (e ▸ rangef i j)
    simp [C2Lift.load,ne]

private theorem trial_lower {m : ℕ}
    (x : Fin (2*m-1) → ℝ) (low : ∀ k, |x k| ≤ 76) (k : ℕ) :
    exp (-76) ≤ slackSeq (n:=m) x k := by
  unfold slackSeq
  split
  · exact exp_le_exp.mpr (abs_le.mp (low _)).1
  · exact exp_le_one_iff.mpr (by norm_num)

private theorem trial_index {m : ℕ} (u : Fin (2*m-1) → ℝ) (k : Fin (2*m-1)) :
    slackSeq (n:=m) u (k.val+1) = exp (u k) := by
  unfold slackSeq
  rw [dif_pos (by omega)]
  rfl

theorem toTrial (x : Label (n+1) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) (bounds : ∀ i, |x i| ≤ 76)
    {cost : ℝ} (ineq : cost ≤ C2Lift.trialExcess (entries x)
      (slackSeq (n:=n+1) (fun i => x (.inr (.inl i))))
      (slackSeq (n:=n+1) (fun i => x (.inr (.inr i))))) :
    Cloitre.Trial n (exp (4*76)) (exp (-76)) cost := by
  refine ⟨entries x,slackSeq (n:=n+1) (fun i => x (.inr (.inl i))),
    slackSeq (n:=n+1) (fun i => x (.inr (.inr i))),fun i => unscale x (rowTag i),
    fun j => unscale x (colTag j),?_,?_,?_,?_,?_,?_,?_,ineq⟩
  · intro i
    have h := bal (rowTag i)
    rw [load_row] at h
    simpa [rowTag,slacks,entries] using h
  · apply trial_balanced x bal Sum.inl C2Lift.diff
    · intro i j; unfold C2Lift.diff; omega
    · intro i j k
      simp [labels, Fin.ext_iff, diff, C2Lift.diff]
      all_goals omega
  · apply trial_balanced x bal Sum.inr C2Lift.plus
    · intro i j; unfold C2Lift.plus; omega
    · intro i j k
      simp [labels, Fin.ext_iff, plus, C2Lift.plus]
      all_goals omega
  · intro i j
    have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
    have diffEq : C2Lift.diff i j = (diff (i,j)).val + 1 := by simp [C2Lift.diff,diff]
    have plusEq : C2Lift.plus i j = (plus (i,j)).val + 1 := rfl
    rw [entries,unscale_prices hp,along_xy,diffEq,plusEq, trial_index, trial_index,
      exp_add,exp_add]
    simp [unscale,axisHalf,signed,rows,cols,rowTag,colTag]
  · intro i j
    have h : along x (labels (i,j)) ≤ 4*76 := by
      exact (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (calc
        _ ≤ ∑ _l ∈ labels (i,j), (76:ℝ) := sum_le_sum (fun l _ => bounds l)
        _ = 4*76 := by simp))
    rw [entries,prices,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr h) (by positivity)
  · intro k _
    exact trial_lower (m:=n+1) _ (fun i => bounds (.inr (.inl i))) k
  · intro k _
    exact trial_lower (m:=n+1) _ (fun i => bounds (.inr (.inr i))) k

end QD.Queens.StartFit
end
end PartFitTrial

-- FitDoubling.lean
section PartFitDoubling
/-! The lifted trial compares the reduced objective on two actual boards.
Only the fine-board fit needs to minimize the objective for this step. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private lemma halves_pos {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (k : ℕ) :
    0 < halves s k := by
  unfold halves
  split
  · exact hs _
  · exact div_pos (add_pos (hs _) (hs _)) (by norm_num)

/-- A finite equality for the lifted candidate before minimization. -/
theorem lifted_cost (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (s0 : s 0 = 1) (t0 : t 0 = 1) :
    reduced (2*(n+1)) (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t)) -
      2*reduced (n+1) (toLogs a b s t) = C2Lift.trialExcess (entries (toLogs a b s t)) s t := by
  rw [cost_form (by omega) _ _ _ _ (halves_pos hs) (halves_pos ht)
    (by simpa [halves] using s0) (by simpa [halves] using t0),
    cost_form (by omega) a b s t hs ht s0 t0,double_sum,double_sum,
    C2Lift.trialExcess,←double_mass a b s t hs ht,←double_pen,←double_pen]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

private lemma slackSeq_pos (u : Fin (2*n-1) → ℝ) (k : ℕ) :
    0 < slackSeq (n:=n) u k := by
  unfold slackSeq
  split
  · exact exp_pos _
  · exact zero_lt_one

private lemma log_slackSeq (u : Fin (2*n-1) → ℝ) (k : Fin (2*n-1)) :
    log (slackSeq (n:=n) u (k.val+1)) = u k := by
  rw [slackSeq,dif_pos (by omega),log_exp]
  rfl

theorem reconstruct_logs (x : Label n → ℝ) :
    toLogs (fun i => x (rowTag i)) (fun j => x (colTag j))
      (slackSeq (n:=n) (fun i => x (.inr (.inl i))))
      (slackSeq (n:=n) (fun i => x (.inr (.inr i)))) = x := by
  funext l
  rcases l with (i|j)|(i|j)
  · rfl
  · rfl
  · exact log_slackSeq (n:=n) (fun k => x (.inr (.inl k))) i
  · exact log_slackSeq (n:=n) (fun k => x (.inr (.inr k))) j

theorem doubled_trial (x : Label (n+1) → ℝ) (y : Label (2*(n+1)) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) (bounds : ∀ i, |x i| ≤ 76)
    (opt : ∀ z : Label (2*(n+1)) → ℝ, objective y ≤ objective z) :
    Cloitre.Trial n (exp (4*76)) (exp (-76)) (reduced (2*(n+1)) y - 2*reduced (n+1) x) := by
  apply toTrial x bal bounds
  have E := lifted_cost (fun i => x (rowTag i)) (fun j => x (colTag j))
    (slackSeq (n:=n+1) (fun i => x (.inr (.inl i))))
    (slackSeq (n:=n+1) (fun i => x (.inr (.inr i))))
    (slackSeq_pos (n:=n+1) _) (slackSeq_pos (n:=n+1) _)
    (by simp [slackSeq]) (by simp [slackSeq])
  rw [reconstruct_logs] at E
  rw [←E]
  gcongr
  unfold reduced
  gcongr
  exact opt _
end QD.Queens.StartFit
end
end PartFitDoubling

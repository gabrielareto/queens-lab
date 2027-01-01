module

public import OddQueens.Extremum

@[expose] public section

/-!
Fixed-basis rounding for the near-optimality hypothesis in Davies,
Peaceable Queens on Odd Squares, (4.5). The ordered ring can be the reals.
The numerical certificate and the two geometric implications are separate
inputs. No conclusion of the official conjecture is an input.
-/
open Finset OddQueens.Model
namespace FixedBox
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I : Type} [Fintype I]

/-- Twice the signed rounding errors are in the unit cube. The last
direction (none) is a fixed translation, not a tenth rounding choice. -/
theorem round_box (B : I → I → ℤ) (phase goal shift : I → R)
    (nearest : ∀ x : R, ∃ z : ℤ, |2*((z:R)-x)| ≤ 1)
    (span : ∀ v : I → R, ∃ c : I → R, ∀ j, ∑ i, c i * (B i j:R) = v j) :
    ∃ (z : I → R) (u : Option I → R),
      (∀ j, ∃ a : ℤ, z j = phase j + (a:R)) ∧ u none = 1 ∧ (∀ j, |u j| ≤ 1) ∧
      ∀ j, 2*(z j-goal j) = shift j + ∑ i, u (some i) * (B i j:R) := by
  obtain ⟨c,hc⟩ := span (fun j => goal j - phase j)
  obtain ⟨d,hd⟩ := span shift
  have chooseHalf : ∀ j, ∃ a : ℤ, |2*((a:R)-c j)-d j| ≤ 1 := by
    intro j
    obtain ⟨a,ha⟩ := nearest (c j + d j / 2)
    refine ⟨a,?_⟩
    rw [show 2*((a:R)-c j)-d j = 2*((a:R)-(c j+d j/2)) by ring]
    exact ha
  choose a ha using chooseHalf
  let z : I → R := fun j => phase j + ((∑ i, a i * B i j : ℤ):R)
  let u : Option I → R := fun j => match j with
    | none => 1
    | some i => 2*((a i:R)-c i)-d i
  refine ⟨z,u,fun j => ⟨_,rfl⟩,rfl,?_,?_⟩
  · intro j
    cases j with
    | none => exact le_of_eq abs_one
    | some i => exact ha i
  · intro j
    simp only [u,z,Int.cast_sum,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,
      ← mul_sum,hc,hd]
    ring


def lin (p u : Option I → R) := ∑ i, p i * u i
def quad (q : Option I → Option I → R) (u : Option I → R) :=
  ∑ i, ∑ j, q i j * u i * u j

theorem lin_le (p u : Option I → R) (hu : ∀ i, |u i| ≤ 1) :
    |lin p u| ≤ ∑ i, |p i| := by
  unfold lin
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu i)

theorem quad_le (q : Option I → Option I → R) (u : Option I → R)
    (hu : ∀ i, |u i| ≤ 1) :
    |quad q u| ≤ ∑ i, ∑ j, |q i j| := by
  unfold quad
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hu j)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hu i))
end FixedBox

open OddQueens.Model Finset
namespace FixedBox
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
abbrev Index := Fin 9
abbrev Dir := Option Index

structure Frame (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  B : Index → Index → ℤ
  phase : Index → R
  goal : Index → R
  shift : Index → R
  p : Dir → R
  white : Dir → Dir → R
  black : Dir → Dir → R
  span : ∀ v : Index → R, ∃ c : Index → R, ∀ j, ∑ i, c i * (B i j:R) = v j
  thin : 10^12 * (∑ i, |p i|) ≤ 700
  wcost : (∑ i, ∑ j, |white i j|) ≤ 66400
  bcost : (∑ i, ∑ j, |black i j|) ≤ 66400

/-- p lists the linear coefficients before the factor q*xi or -p*xi.
Each quadratic matrix can drop its positive diagonal terms. With doubled
coordinates the matrix gives four times the retained quadratic form. -/
def Build (n : ℕ) (X T : R) (F : Frame R) : Prop :=
  ∀ (z : Index → R) (u : Dir → R),
    (∀ j, ∃ a : ℤ, z j = F.phase j + (a:R)) → u none = 1 → (∀ j, |u j| ≤ 1) →
    (∀ j, 2*(z j-F.goal j) = F.shift j + ∑ i, u (some i) * (F.B i j:R)) →
    ∃ w b : ℕ, Coexist n w b ∧
      1000*(4*T+quad F.white u) ≤ 4000*(w:R)+172*X*|lin F.p u| ∧
      1000*(4*T+quad F.black u) ≤ 4000*(b:R)+172*X*|lin F.p u|

theorem sufficient (X T : R) (big : 223600000000000 ≤ X)
    (n : ℕ) (F : Frame R) (nearest : ∀ x : R, ∃ z : ℤ, |2*((z:R)-x)| ≤ 1)
    (build : Build n X T F) :
    let h : R := 16600 + 31*X/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ X := by
  obtain ⟨z,u,hz,h0,hu,hrep⟩ := round_box F.B F.phase F.goal F.shift nearest F.span
  obtain ⟨w,b,hc,hw,hb⟩ := build z u hz h0 hu hrep
  have hn : 0 ≤ X := by linarith only [big]
  have e := lin_le F.p u hu
  have f : 10^12 * |lin F.p u| ≤ 700 := by linarith only [e,F.thin]
  have g := mul_le_mul_of_nonneg_left f hn
  have aw := (quad_le F.white u hu).trans F.wcost
  have ab := (quad_le F.black u hu).trans F.bcost
  have lo : min w b ≤ A250000 n :=
    le_csSup (OddQueens.Opt.common_bound _)
      (OddQueens.Opt.trim hc (min_le_left _ _) (min_le_right _ _))
  have hl : T ≤ (A250000 n:R) + (16600 + 31*X/10^12) := by
    rcases le_total w b with l|l
    · rw [min_eq_left l] at lo
      have h : (w:R) ≤ (A250000 n:R) := Nat.cast_le.mpr lo
      linarith only [h,hw,(abs_le.mp aw).1,g,hn]
    · rw [min_eq_right l] at lo
      have h : (b:R) ≤ (A250000 n:R) := Nat.cast_le.mpr lo
      linarith only [h,hb,(abs_le.mp ab).1,g,hn]
  exact ⟨by linarith only [hn],hl,by linarith only [big]⟩

theorem threshold {X T : R} {n : ℕ} (big : 5*10^28 ≤ n)
    (pos : 0 ≤ X) (sq : X*X = (n:R))
    (F : Frame R) (nearest : ∀ x : R, ∃ z : ℤ, |2*((z:R)-x)| ≤ 1)
    (build : Build n X T F) :
    let h : R := 16600 + 31*X/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ X := by
  have y : (223600000000000:R) ≤ X := by
    have low : (50000000000000000000000000000:R) ≤ (n:R) := by
      exact_mod_cast big
    by_contra h
    have e := mul_le_mul_of_nonneg_left (le_of_not_ge h) pos
    linarith only [e,h,low,sq]
  exact sufficient X T y n F nearest build

end FixedBox

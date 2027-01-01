module

public import OddQueens.Polynomial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Standard real analysis used in the specialization of the ordered-field proof.
-/
open ExactRay ExactRay.Jet
namespace RayReal

theorem poly_cont (cs : List ℤ) : Continuous (fun t : ℝ => eval t cs) := by
  induction cs with
  | nil => simp only [eval]; exact continuous_const
  | cons c cs h =>
    simp only [eval]
    exact continuous_const.add (continuous_id.mul h)

theorem ivt (l u : ℝ) (lu : l ≤ u) (hl : ev l P ≤ 0) (hu : 0 ≤ ev u P) :
    ∃ t, l ≤ t ∧ t ≤ u ∧ ev t P = 0 := by
  obtain ⟨t,⟨tl,tu⟩,ht⟩ := intermediate_value_Icc lu (poly_cont P.val).continuousOn
    (show (0:ℝ) ∈ Set.Icc (eval l P.val) (eval u P.val) from ⟨hl,hu⟩)
  exact ⟨t,tl,tu,ht⟩

theorem roots (c : ℝ) (h : 0 ≤ c) : ∃ y : ℝ, 0 ≤ y ∧ y*y=c :=
  ⟨Real.sqrt c,Real.sqrt_nonneg c,Real.mul_self_sqrt h⟩

theorem nearest (y : ℝ) : ∃ z : ℤ, |2*((z:ℝ)-y)| ≤ 1 := by
  refine ⟨round y,?_⟩
  have two : (0:ℝ) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)
  rw [abs_mul,abs_of_pos two,abs_sub_comm]
  linarith only [abs_sub_round y]
end RayReal

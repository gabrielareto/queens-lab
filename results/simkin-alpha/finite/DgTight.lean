import DiagFix
/-! Control. For order one, both diagonal labels are distinct despite
having identical singleton fibers. Losing this multiplicity would halve
the sum of squares. -/
noncomputable section
namespace AlphaBoard
open Finset Real QD.Queens QD.Queens.StartFit

theorem two_families :
    (∑ l, (project (fun _ _ : Fin 1 => (1:ℝ)) l)^2) = 2 := by
  let u := fun _ _ : Fin 1 => (1:ℝ)
  have every (l : Diag 1) : project u l = 1 := by
    rcases l with l|l
    · have h : l = diff ((0:Fin 1),(0:Fin 1)) := by ext; omega
      rw [h]; simp [project,u,labels,Finset.filter_singleton]
    · have h : l = plus ((0:Fin 1),(0:Fin 1)) := by ext; omega
      rw [h]; simp [project,u,labels,Finset.filter_singleton]
  change (∑ l, (project u l)^2) = 2
  simp only [every, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  norm_num [Diag, Fintype.card_sum]
#print axioms two_families
end AlphaBoard

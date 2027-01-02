import Board

/-! The two finite diagonal families on the ordinary board. The squared norm
of the projection operator is at most 2n. We use both families explicitly
and require no reflection invariance of the candidate or its repair. -/
noncomputable section
namespace AlphaBoard
open Finset Real QD.Queens QD.Queens.StartFit
variable {n : ℕ}

private def slice (u : Fin n → Fin n → ℝ) (i : Fin n) (l : Diag n) : ℝ :=
  ∑ j, if Sum.inr l ∈ labels (i,j) then u i j else 0

/-- A fixed ordinary diagonal meets a row in at most one cell. -/
private theorem slice_cases (i : Fin n) (l : Diag n) :
    (∃ j, ∀ u : Fin n → Fin n → ℝ, slice u i l = u i j) ∨
    (∀ u : Fin n → Fin n → ℝ, slice u i l = 0) := by
  by_cases hit : ∃ j, Sum.inr l ∈ labels (i,j)
  · obtain ⟨j,hj⟩ := hit
    left
    refine ⟨j, fun u => ?_⟩
    unfold slice
    rw [sum_eq_single_of_mem j (mem_univ j), ite_eq_left hj]
    intro k _ hne
    exact ite_eq_right (fun hk => hne (diag_unique i l k j hk hj))
  · right
    intro u
    exact sum_eq_zero fun j _ => ite_eq_right (fun hj => hit ⟨j,hj⟩)

theorem project_add (f g : Fin n → Fin n → ℝ) (l : Diag n) :
    project (fun i j => f i j + g i j) l = project f l + project g l := by
  unfold project
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem project_total (u : Fin n → Fin n → ℝ) :
    (∑ l, project u l) = 2 * ∑ i, ∑ j, u i j := by
  unfold project
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type]
  simp [labels, two_mul]

theorem project_square (u : Fin n → Fin n → ℝ) :
    (∑ l, (project u l)^2) ≤ (n:ℝ) * (2 * ∑ i, ∑ j, (u i j)^2) := by
  rw [← project_total (fun i j => (u i j)^2), mul_sum]
  apply sum_le_sum
  intro l _
  have hsq (i : Fin n) : (slice u i l)^2 = slice (fun i j => (u i j)^2) i l := by
    rcases slice_cases i l with ⟨j,h⟩ | h
    · simp only [h]
    · simp only [h, zero_pow (by decide : 2 ≠ 0)]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => slice u i l)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsq] at h
  exact h

theorem project_small (hn : 0 < (n : ℝ)) (u : Fin n → Fin n → ℝ)
    (hub : ∀ i j, |u i j| ≤ (1/30000)/(n:ℝ)) (l : Diag n) :
    |project u l| ≤ 1/30000 := by
  have aux (i : Fin n) : |slice u i l| ≤ (1/30000)/(n:ℝ) := by
    rcases slice_cases i l with ⟨j,h⟩ | h
    · rw [h]; exact hub i j
    · rw [h, abs_zero]; positivity
  apply (abs_sum_le_sum_abs (fun i => slice u i l) univ).trans
  apply (sum_le_card_nsmul _ _ _ (fun i _ => aux i)).trans
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']

theorem diag_fix (hn : 0 < (n : ℝ)) (z : Label n → ℝ) (h : Tests z)
    (u : Fin n → Fin n → ℝ) (hu : (∑ i, ∑ j, (u i j)^2) ≤ 2/10^130)
    (hub : ∀ i j, |u i j| ≤ (1/30000)/(n:ℝ)) :
    ∃ v : Diag n → ℝ,
      (∀ l, vac z l + v l + project (fun i j => cell z i j + u i j) l = 1) ∧
      (∀ l, 173/1000 ≤ vac z l ∧ 173/1000 ≤ vac z l + v l) ∧
      (∑ l, (v l)^2) ≤ (n:ℝ) * (5/10^130) := by
  let v : Diag n → ℝ := fun l => -(diagErr z l + project u l)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro l
    rw [project_add]
    dsimp [v,diagErr]
    ring
  · intro l
    have H := h.vac l
    have a := (abs_le.mp (h.p l)).2
    have b := (abs_le.mp (project_small hn u hub l)).2
    dsimp only [v]
    constructor <;> linarith only [H,a,b]
  · have aux : ∀ a b : ℝ, (-(a+b))^2 ≤ 11 * a^2 + (11/10) * b^2 := by
      intro a b
      nlinarith only [sq_nonneg (10*a-b)]
    calc
      (∑ l, (v l)^2) ≤ ∑ l, (11 * (diagErr z l)^2 + (11/10) * (project u l)^2) :=
        sum_le_sum fun l _ => aux _ _
      _ = 11 * (∑ l, (diagErr z l)^2) + (11/10) * (∑ l, (project u l)^2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 11 * ((n:ℝ)/10^134) + (11/10) * ((n:ℝ) * (2 * (2/10^130))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h.p2 (by norm_num))
          (mul_le_mul_of_nonneg_left ((project_square u).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num)) hn.le))
            (by norm_num))
      _ ≤ (n:ℝ) * (5/10^130) := by linarith only [hn]

#print axioms AlphaBoard.diag_fix
end AlphaBoard

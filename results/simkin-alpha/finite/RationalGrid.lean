import Approx
/- Simkin A, general computable enclosure. All programs use rational arithmetic. -/
namespace QueenGrid
open Finset QD.Queens QD.Queens.StartFit Real

def M (d : ℕ) := 200000*d

def upper (d : ℕ) (t : ℚ) : ℚ :=
  ((1-t/(M d : ℚ))⁻¹)^(M d)

abbrev Mesh (n d : ℕ) := Label n → Fin (152*d+1)

def coord {n d : ℕ} (a : Mesh n d) (i : Label n) : ℚ :=
  ((a i).val : ℚ)/d - 76 - 1/(d:ℚ)

def energy {n d : ℕ} (a : Mesh n d) : ℚ :=
  (∑ b ∈ support (univ : Finset (Square n)), upper d (∑ i ∈ b, coord a i) / (n:ℚ)) +
  (∑ l : Diag n, upper d (coord a (.inr l))) - ∑ i, coord a i

def values (n d : ℕ) := (univ : Finset (Mesh n d)).image energy
theorem populated (n d : ℕ) : (values n d).Nonempty :=
  ⟨_,mem_image.mpr ⟨fun _ => 0,mem_univ _,rfl⟩⟩

def minimum (n d : ℕ) : ℚ := (values n d).min' (populated n d)
def estimate (n d : ℕ) : ℚ :=
  1 - (minimum n d - (4*n-2 : ℚ) - n) / n

lemma upper_bounds {d : ℕ} (hd : 0 < d) {t : ℚ}
    (ht : |(t:ℝ)| ≤ 308) :
    exp (t:ℝ) ≤ (upper d t:ℝ) ∧ (upper d t:ℝ) ≤ exp ((t:ℝ) + 1/(d:ℝ)) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have em : (M d : ℝ) = 200000*(d:ℝ) := by simp [M]
  have mp : 0 < (M d:ℝ) := by linarith
  obtain ⟨tl,tu⟩ := abs_le.mp ht
  have hmt : 0 < (M d : ℝ) - t := by linarith
  have h : 0 < 1-(t:ℝ)/(M d:ℝ) := by
    rw [sub_pos, div_lt_iff₀ mp]
    linarith
  unfold upper
  push_cast
  have e : ((1-(t:ℝ)/(M d:ℝ))⁻¹)^M d =
      exp ((M d:ℝ)*log (1-(t:ℝ)/(M d:ℝ))⁻¹) := by
    rw [Real.exp_natCast_mul, Real.exp_log (inv_pos.mpr h)]
  rw [e,exp_le_exp,exp_le_exp]
  constructor
  · rw [Real.log_inv]
    have w := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) mp.le
    rw [show 1-(t:ℝ)/(M d:ℝ)-1 = -((t:ℝ)/M d) by ring, mul_neg,
      mul_div_cancel₀ _ mp.ne'] at w
    linarith
  · refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) mp.le).trans ?_
    have eq : (1-(t:ℝ)/(M d:ℝ))⁻¹-1 = (t:ℝ)/((M d:ℝ)-t) := by
      rw [← div_self mp.ne', ← sub_div,inv_div,div_self mp.ne',div_sub_one hmt.ne']
      ring
    rw [eq,← mul_div_assoc,div_le_iff₀ hmt,add_mul,one_div,inv_mul_eq_div]
    have t2 : (t:ℝ)^2 ≤ 94864 := by nlinarith
    have e2 : (94864:ℝ) ≤ ((M d:ℝ)-t)/d := (le_div_iff₀ dp).mpr (by linarith)
    nlinarith

variable {n d : ℕ}

noncomputable def liftGrid (a : Mesh n d) (i : Label n) : ℝ := coord a i

theorem coord_bd (a : Mesh n d) (hd : 0 < d) (i : Label n) :
    |liftGrid a i| ≤ 77 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : ((a i).val:ℝ) ≤ 152*d := by exact_mod_cast Nat.lt_succ_iff.mp (a i).isLt
  have h3 := (div_le_iff₀ dp).mpr h2
  have h4 : 1/(d:ℝ) ≤ 1 := by rw [div_le_iff₀ dp]; linarith
  unfold liftGrid coord
  push_cast
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (a i).val / (d:ℝ) by positivity,
    show (0:ℝ) ≤ 1/(d:ℝ) by positivity]

theorem near {x : Label n → ℝ} (hx : Fitted x) (hd : 0 < d) :
    ∃ a : Mesh n d, ∀ i, liftGrid a i + 1/(d:ℝ) ≤ x i ∧ x i ≤ liftGrid a i + 2/(d:ℝ) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let k := fun i => ⌊(x i+76)*d⌋₊
  have ht (i) : (k i:ℝ) ≤ (x i+76)*d :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp (hx.bounded i)).1]) dp.le)
  have he (i) : k i < 152*d+1 := by
    apply Nat.lt_succ_of_le
    have hb : (k i:ℝ) ≤ 152*d := (ht i).trans
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hx.bounded i)).2]) dp.le)
    exact_mod_cast hb
  refine ⟨fun i => ⟨k i,he i⟩,fun i => ?_⟩
  have h1 := (div_le_iff₀ dp).mpr (ht i)
  have h2 : x i+76 ≤ ((k i:ℝ)+1)/d :=
    (le_div_iff₀ dp).mpr (Nat.lt_floor_add_one _).le
  rw [add_div] at h2
  simp only [liftGrid, coord, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]
  rw [show (2:ℝ)/d = 1/(d:ℝ) + 1/(d:ℝ) by ring]
  constructor <;> linarith

lemma cell_bounds (hd : 0 < d) (a : Mesh n d) (s : Square n) :
    exp (QD.along (liftGrid a) (labels s)) ≤ (upper d (∑ i ∈ labels s, coord a i):ℝ) ∧
    (upper d (∑ i ∈ labels s, coord a i):ℝ) ≤
      exp (QD.along (liftGrid a) (labels s) + 1/(d:ℝ)) := by
  have bound : |QD.along (liftGrid a) (labels s)| ≤ 308 := calc
    _ ≤ ∑ i ∈ labels s, |liftGrid a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ labels s, (77:ℝ) := sum_le_sum (fun i _ => coord_bd a hd i)
    _ = _ := by simp; norm_num
  have eq : (↑(∑ i ∈ labels s, coord a i) : ℝ) = QD.along (liftGrid a) (labels s) := by
    simp [QD.along,liftGrid]
  have tmp := upper_bounds hd (t:=∑ i ∈ labels s, coord a i) (by rwa [eq])
  rwa [eq] at tmp

lemma diagonal_bounds (hd : 0 < d) (a : Mesh n d) (i : Label n) :
    exp (liftGrid a i) ≤ (upper d (coord a i):ℝ) ∧
    (upper d (coord a i):ℝ) ≤ exp (liftGrid a i + 1/(d:ℝ)) :=
  upper_bounds hd ((coord_bd a hd i).trans (by norm_num))

lemma energy_cast (a : Mesh n d) :
    (energy a : ℝ) =
    (∑ b ∈ support (univ : Finset (Square n)), (upper d (∑ i ∈ b, coord a i):ℝ) / n) +
    (∑ l : Diag n, (upper d (coord a (.inr l)):ℝ)) - ∑ i, liftGrid a i := by
  unfold energy liftGrid
  push_cast
  rfl

lemma low {x : Label n → ℝ} (hx : Fitted x) (hd : 0 < d) :
    objective x ≤ (minimum n d:ℝ) := by
  obtain ⟨a,_,he⟩ := mem_image.mp (min'_mem _ (populated n d))
  unfold minimum
  rw [← he, energy_cast]
  refine (hx.optimal (liftGrid a)).trans ?_
  unfold objective
  refine sub_le_sub (add_le_add ?_ ?_) le_rfl
  · rw [cells,cells]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_right (cell_bounds hd a (i,j)).1 (by positivity)
  · exact sum_le_sum fun l _ => (diagonal_bounds hd a (.inr l)).1

lemma high {x : Label n → ℝ} (hx : Fitted x) (hd : 0 < d) :
    (minimum n d:ℝ) ≤ objective x + (n:ℝ)*(12/(d:ℝ)) := by
  obtain ⟨a,ha⟩ := near hx hd
  have le : minimum n d ≤ energy a := min'_le _ _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  refine (show (minimum n d:ℝ) ≤ (energy a:ℝ) by exact_mod_cast le).trans ?_
  rw [energy_cast,objective]
  have sl : (∑ i, x i) ≤ (∑ i, liftGrid a i) + (n:ℝ)*(12/(d:ℝ)) := calc
    _ ≤ ∑ i, (liftGrid a i + 2/(d:ℝ)) := sum_le_sum (fun i _ => (ha i).2)
    _ = (∑ i, liftGrid a i) + (Fintype.card (Label n):ℝ) * (2/(d:ℝ)) := by
      rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      have c : Fintype.card (Label n) ≤ 6*n := by
        simp only [Label,Fintype.card_sum,Fintype.card_fin]; omega
      have c' : (Fintype.card (Label n):ℝ) ≤ 6*n := by exact_mod_cast c
      linarith only [mul_le_mul_of_nonneg_right c' (show (0:ℝ) ≤ 2/(d:ℝ) by positivity),
        show (6*(n:ℝ))*(2/(d:ℝ)) = n*(12/(d:ℝ)) by ring]
  rw [show ∀ u v w : ℝ, u-v+w = u-(v-w) from fun u v w => by ring]
  refine sub_le_sub (add_le_add ?_ ?_) (by linarith only [sl])
  · rw [cells,cells]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine div_le_div_of_nonneg_right ((cell_bounds hd a (i,j)).2.trans (exp_le_exp.mpr ?_)) (by positivity)
    have h := sum_le_sum (s:=labels (i,j)) (fun k _ => (ha k).1)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,labelCard] at h
    norm_num at h
    unfold QD.along
    rw [one_div]; linarith only [h,show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity]
  · exact sum_le_sum fun l _ => (diagonal_bounds hd a (.inr l)).2.trans (exp_le_exp.mpr (ha _).1)
end QueenGrid
#print axioms QueenGrid.upper_bounds
#print axioms QueenGrid.low
#print axioms QueenGrid.high

import Local

/-! Local variation controls for the stored rational data. Adjacent pieces may
jump. This proof includes the entire jump whenever a seam is crossed. -/
namespace AlphaBoard
open QD.Queens
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def sumCoeffs (p : List ℤ) := p.foldr (· + ·) 0
private def sizeTest (p : List ℤ) : Bool := decide (p.length ≤ 54 ∧ mass p ≤ 6*scale)
private def joinTest (p q : List ℤ) : Bool :=
  decide ((sumCoeffs p - q.headD 0).natAbs * 10^40 ≤ scale)
private def seams : List (List ℤ) → Bool
  | [] => true
  | a :: xs => (match xs with
                | [] => true
                | b :: _ => joinTest a b) && seams xs

private theorem tables :
    (axialData.all sizeTest = true ∧ seams axialData = true) ∧
    (slantData.all sizeTest = true ∧ seams slantData = true) := by
  decide +kernel

private theorem seam_at {p : List (List ℤ)} (hp : seams p = true)
    (i : ℕ) (hi : i < p.length) (hj : i+1 < p.length) :
    joinTest p[i] p[i+1] = true := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rw [seams.eq_def, Bool.and_eq_true] at hp
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hj
      | cons b ys => exact hp.1
    | succ i =>
      rw [List.getElem_cons_succ, List.getElem_cons_succ]
      exact ih hp.2 i (by simpa using hi) (by simpa using hj)

private lemma scale_pos_ct : (0:ℚ) < scale := by unfold scale; positivity

private lemma one_value (p : List ℤ) : horner p 1 = (sumCoeffs p:ℚ) := by
  induction p with
  | nil => change (0:ℚ) = ((0:ℤ):ℚ); exact Int.cast_zero.symm
  | cons a xs ih =>
    change (a:ℚ) + 1 * horner xs 1 = ((a+sumCoeffs xs:ℤ):ℚ)
    rw [Int.cast_add, ih, one_mul]

private lemma zero_value (p : List ℤ) : horner p 0 = (p.headD 0:ℚ) := by
  cases p with
  | nil => change (0:ℚ) = ((0:ℤ):ℚ); exact Int.cast_zero.symm
  | cons a xs =>
    change (a:ℚ) + 0 * horner xs 0 = (a:ℚ)
    rw [zero_mul, add_zero]

private lemma jump_bound {p q : List ℤ} (h : joinTest p q = true) :
    |horner p 1 / scale - horner q 0 / scale| ≤ 1/10^40 := by
  have hc : (sumCoeffs p - q.headD 0).natAbs * 10^40 ≤ scale := of_decide_eq_true h
  have hr : ((sumCoeffs p - q.headD 0).natAbs:ℚ) * 10^40 ≤ scale := by
    exact_mod_cast hc
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at hr
  rw [one_value, zero_value, div_sub_div_same, abs_div, abs_of_pos scale_pos_ct,
    div_le_div_iff₀ scale_pos_ct (by norm_num), one_mul]
  exact hr

private theorem horner_diff (p : List ℤ) (x y : ℚ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |horner p x - horner p y| ≤ (p.length:ℚ) * mass p * |x-y| := by
  induction p with
  | nil =>
    change |(0:ℚ) - 0| ≤ ((0:ℕ):ℚ) * ((0:ℕ):ℚ) * |x-y|
    simp
  | cons a xs ih =>
    have e : horner (a::xs) x - horner (a::xs) y =
        x * (horner xs x - horner xs y) + (x-y) * horner xs y := by
      change ((a:ℚ) + x * horner xs x) - ((a:ℚ) + y * horner xs y) = _
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁ := (mul_le_mul_of_nonneg_right hx (abs_nonneg (horner xs x - horner xs y))).trans
      ((one_mul _).le.trans ih)
    have h₂ := mul_le_mul_of_nonneg_left (horner_abs xs y hy) (abs_nonneg (x-y))
    apply (add_le_add h₁ h₂).trans
    have hm : (mass xs:ℚ) ≤ mass (a::xs) := by
      exact_mod_cast (show mass xs ≤ mass (a::xs) from Nat.le_add_left _ _)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (xs.length:ℚ)+1)) (abs_nonneg (x-y)))
    exact le_of_eq (by ring)

private theorem local_diff {p : List ℤ} (hp : sizeTest p = true)
    {x y : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |horner p x / scale - horner p y / scale| ≤ 324 * |x-y| := by
  have ho : p.length ≤ 54 ∧ mass p ≤ 6*scale := of_decide_eq_true hp
  have hl : (p.length:ℚ) ≤ 54 := by exact_mod_cast ho.1
  have hm : (mass p:ℚ) ≤ 6*scale := by exact_mod_cast ho.2
  rw [div_sub_div_same, abs_div, abs_of_pos scale_pos_ct, div_le_iff₀ scale_pos_ct]
  apply (horner_diff p x y hx hy).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hl hm (by positivity) (by norm_num))
      (abs_nonneg (x-y))).trans
  exact le_of_eq (by ring)

private theorem panel {p : List (List ℤ)} (hp : 0 < p.length)
    {x : ℚ} (hl : 0 ≤ x) (hu : x < 1) :
    ∃ i : ℕ, ∃ hi : i < p.length, ∃ u : ℚ, 0 ≤ u ∧ u < 1 ∧
    (p.length:ℚ)*x = i+u ∧ stored p x = horner p[i] u / scale := by
  let t := (p.length:ℚ)*x
  have hp' : (0:ℚ) < p.length := by exact_mod_cast hp
  have h₀ : 0 ≤ t := mul_nonneg hp'.le hl
  have h₁ : t < p.length := by simpa [t] using mul_lt_mul_of_pos_left hu hp'
  have hi : ⌊t⌋₊ < p.length := by
    exact_mod_cast ((Nat.floor_le h₀).trans_lt h₁)
  have he : min ⌊t⌋₊ (p.length-1) = ⌊t⌋₊ := min_eq_left (by omega)
  refine ⟨⌊t⌋₊, hi, t-(⌊t⌋₊:ℚ), sub_nonneg.mpr (Nat.floor_le h₀), ?_, ?_, ?_⟩
  · linarith only [Nat.lt_floor_add_one t]
  · change t = _
    ring
  · unfold stored
    simp only [← show t = (p.length:ℚ)*x from rfl, he, List.getElem?_eq_getElem hi,
      Option.getD_some]

private theorem stored_le {p : List (List ℤ)} (hp : 0 < p.length)
    (hlen : p.length ≤ 128) (ok : p.all sizeTest = true ∧ seams p = true)
    {x y : ℚ} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hxy : x ≤ y) (hd : y-x ≤ 2/10^24) :
    |stored p x - stored p y| ≤ 1/10^18 := by
  obtain ⟨i,hi,u,hu₀,hu₁,eu,ox⟩ := panel hp hx.1 hx.2
  obtain ⟨j,hj,v,hv₀,hv₁,ev,oy⟩ := panel hp hy.1 hy.2
  have l : (p.length:ℚ) ≤ 128 := by exact_mod_cast hlen
  have gap₀ : (i:ℚ)+u ≤ (j:ℚ)+v := by
    rw [← eu, ← ev]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  have gap₁ : ((j:ℚ)+v)-((i:ℚ)+u) ≤ 256/10^24 := by
    rw [← eu, ← ev, ← mul_sub]
    apply (mul_le_mul l hd (sub_nonneg.mpr hxy) (by norm_num)).trans
    norm_num
  have lij : i < j+1 := by
    have e : (i:ℚ) < ((j+1:ℕ):ℚ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hu₀, hv₁, gap₀]
    exact_mod_cast e
  have lji : j < i+2 := by
    have e : (j:ℚ) < ((i+2:ℕ):ℚ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith only [hv₀, hu₁, gap₁]
    exact_mod_cast e
  have au : |u| ≤ 1 := by rw [abs_of_nonneg hu₀]; exact hu₁.le
  have av : |v| ≤ 1 := by rw [abs_of_nonneg hv₀]; exact hv₁.le
  have si := List.all_eq_true.mp ok.1 _ (List.getElem_mem hi)
  have sj := List.all_eq_true.mp ok.1 _ (List.getElem_mem hj)
  rw [ox, oy]
  rcases (show j=i ∨ j=i+1 by omega) with he|he
  · subst j
    apply (local_diff si au av).trans
    rw [abs_of_nonpos (by linarith only [gap₀] : u-v ≤ 0)]
    linarith only [gap₁]
  · subst j
    rw [Nat.cast_add, Nat.cast_one] at gap₁
    have a := local_diff si au (show |(1:ℚ)| ≤ 1 by norm_num)
    have b := local_diff sj (show |(0:ℚ)| ≤ 1 by norm_num) av
    have c := jump_bound (seam_at ok.2 i hi hj)
    rw [abs_of_nonpos (sub_nonpos.mpr hu₁.le)] at a
    rw [abs_of_nonpos (sub_nonpos.mpr hv₀)] at b
    apply (abs_sub_le _ (horner p[i] 1 / scale) _).trans
    apply (add_le_add a ((abs_sub_le _ (horner p[i+1] 0 / scale) _).trans
      (add_le_add c b))).trans
    linarith only [gap₁]

private theorem stored_diff {p : List (List ℤ)} (hp : 0 < p.length)
    (hlen : p.length ≤ 128) (ok : p.all sizeTest = true ∧ seams p = true)
    {x y : ℚ} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hd : |x-y| ≤ 2/10^24) : |stored p x - stored p y| ≤ 1/10^18 := by
  rcases le_total x y with h|h
  · exact stored_le hp hlen ok hx hy h
      (by linarith only [(abs_le.mp hd).1])
  · rw [abs_sub_comm]
    exact stored_le hp hlen ok hy hx h (abs_le.mp hd).2

private lemma gap_scale {n i j a b : ℕ} (hn : 0 < n) (h : Close n i j)
    (hu : a ≤ b + 2*gapNat i j) (hl : b ≤ a + 2*gapNat i j) :
    |(a:ℚ)/n - (b:ℚ)/n| ≤ 2/10^24 := by
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have hu' : (a:ℚ) ≤ b + 2*(gapNat i j:ℚ) := by exact_mod_cast hu
  have hl' : (b:ℚ) ≤ a + 2*(gapNat i j:ℚ) := by exact_mod_cast hl
  have h' : (gapNat i j:ℚ)*10^24 ≤ n := by
    unfold Close at h
    exact_mod_cast h
  have hab : |(a:ℚ)-b| ≤ 2*(gapNat i j:ℚ) := by
    exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hu']⟩
  rw [div_sub_div_same, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by norm_num)]
  linarith only [hab,h']

variable {n : ℕ}

private lemma axis_diff {i j : Fin n} (h : Close n i.val j.val) :
    |axisArg i - axisArg j| ≤ 2/10^24 := by
  apply gap_scale (Nat.zero_lt_of_lt i.isLt) h <;> unfold gapNat <;> omega

private lemma slant_diff {i j : Fin (2*n-1)} (h : Close n i.val j.val) :
    |slantArg (n:=n) i - slantArg (n:=n) j| ≤ 2/10^24 := by
  have hn : 0 < n := by have := i.isLt; omega
  apply gap_scale hn h <;> unfold gapNat <;> omega

theorem trial_changes : SmallChanges trial := by
  have ax (i j : Fin side) (h : Close side i.val j.val) :
      |stored axialData (axisArg i) - stored axialData (axisArg j)| ≤ 1/10^18 :=
    stored_diff (by rw [axialData_bounds.1]; decide)
      (by rw [axialData_bounds.1]; decide) tables.1
      (axis_range i) (axis_range j) (axis_diff h)
  have dg (i j : Fin (2*side-1)) (h : Close side i.val j.val) :
      |stored slantData (slantArg (n:=side) i) -
       stored slantData (slantArg (n:=side) j)| ≤ 1/10^18 :=
    stored_diff (by rw [slantData_bounds.1]; decide)
      (by rw [slantData_bounds.1]) tables.2
      (slant_range (n:=side) i) (slant_range (n:=side) j) (slant_diff h)
  exact ⟨ax,ax,dg,dg⟩

end AlphaBoard
#print axioms AlphaBoard.trial_changes

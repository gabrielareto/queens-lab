import Geometry

namespace Corner
open VertexQuestion
variable {q W H : ℕ} {x y : Fin q → ℝ}

/-- Pin both coordinate minima at 0 and the right edge at 1.
    This proves uniqueness in the ambient space, not just on the board. -/
theorem normalize (p : Shape x y) (hw : 0 < W)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ W ∧ 0 ≤ y i ∧ y i ≤ W)
    (L R B : Fin q) (hl : x L = 0) (hr : x R = W) (hb : y B = 0) :
    Realized q W := by
  have hw' : 0 < (W : ℝ) := by exact_mod_cast hw
  have nw : (W : ℝ) ≠ 0 := ne_of_gt hw'
  refine ⟨fun i => x i / W, fun i => y i / W, ⟨?_,?_⟩, hw, ?_, ?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := box i
    exact ⟨div_nonneg a hw'.le, (div_le_one hw').mpr b,
           div_nonneg c hw'.le, (div_le_one hw').mpr d⟩
  · intro u v col row dif sum l r b _
    obtain ⟨a,k,t,g⟩ := p.rigid u v
      ⟨fun i j e => col i j (by simp only [e]),
       fun i j e => row i j (by simp only [e]),
       fun i j e => dif i j (by rw [← sub_div, ← sub_div, e]),
       fun i j e => sum i j (by rw [← add_div, ← add_div, e])⟩
    have ha := (g L).1
    have hk := (g B).2
    have ht := (g R).1
    rw [hl, l L (by simp [hl]), mul_zero, add_zero] at ha
    rw [hb, b B (by simp [hb]), mul_zero, add_zero] at hk
    rw [hr, r R (by simp [hr,nw]), ← ha, zero_add] at ht
    have tt : t = 1 / (W : ℝ) := (eq_div_iff nw).mpr ht.symm
    rw [tt, ← ha, ← hk] at g
    constructor
    · funext i
      rw [(g i).1]; ring
    · funext i
      rw [(g i).2]; ring
  · intro i
    rw [mul_div_cancel₀ _ nw, mul_div_cancel₀ _ nw]
    exact p.lattice i
  · intro e he clear
    have int : Whole ((e : ℝ) / W) := by
      apply p.prim
      · intro i j
        rw [show (e : ℝ) / W * (x i - x j) =
              (e : ℝ) * (x i / W) - (e : ℝ) * (x j / W) by ring]
        exact Whole.sub (clear i).1 (clear j).1
      · intro i j
        rw [show (e : ℝ) / W * (y i - y j) =
              (e : ℝ) * (y i / W) - (e : ℝ) * (y j / W) by ring]
        exact Whole.sub (clear i).2 (clear j).2
    obtain ⟨k,hk⟩ := int
    have kpos : (0 : ℝ) < k := hk ▸ div_pos (by exact_mod_cast he) hw'
    have kp : (0 : ℤ) < k := by exact_mod_cast kpos
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    rw [← hk] at k1
    exact_mod_cast (one_le_div hw').mp k1

/-- An occupied lower left corner, with both upper bounds attained. -/
def Ready (q W H : ℕ) : Prop :=
  ∃ x y : Fin q → ℝ, Shape x y ∧
   (∀ i, 0 ≤ x i ∧ x i ≤ W ∧ 0 ≤ y i ∧ y i ≤ H) ∧
   (∃ o, x o = 0 ∧ y o = 0) ∧ (∃ r, x r = W) ∧ (∃ s, y s = H)

theorem Ready.realized (p : Ready q W H) (hw : 0 < W) (hle : H ≤ W) :
    Realized q W := by
  obtain ⟨x,y,h,box,⟨o,ox,oy⟩,⟨r,rx⟩,_⟩ := p
  apply normalize h hw _ o r o ox rx oy
  intro i
  obtain ⟨a,b,c,d⟩ := box i
  exact ⟨a,b,c,le_trans d (by exact_mod_cast hle)⟩

/-- In the new coordinates (y+W,W−x) the added queen is the new origin. -/
theorem Ready.step (p : Ready q W H) : Ready (q+1) (W+H) W := by
  obtain ⟨x,y,h,box,⟨o,ox,oy⟩,⟨r,rx⟩,⟨s,sy⟩⟩ := p
  have sh := (h.turn (wholeNat W) (wholeNat W)).attach r o (by simp [rx]) (by simp [ox,oy])
  refine ⟨_,_,sh,?_,⟨0,rfl,rfl⟩,⟨s.succ,?_⟩,⟨o.succ,?_⟩⟩
  · intro i
    refine Fin.cases (by simp; exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun j => ?_) i
    obtain ⟨a,b,c,d⟩ := box j
    simp only [front_succ, Nat.cast_add]
    refine ⟨add_nonneg c (Nat.cast_nonneg _), ?_, sub_nonneg.mpr b, sub_le_self _ a⟩
    linarith
  · simp [sy,add_comm]
  · simp [ox]

end Corner

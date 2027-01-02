import LocalTransfer
import InnerSum
/-! An alternative sufficient condition that never adds one term per
square in a line. Each segment has its own orientation, shift and length.
The equivalence prevents omissions and double counting at breakpoints. -/

namespace AlphaBoard.Pieces
open Finset GridRule
set_option exponentiation.threshold 2048

def LineRule {n : ℕ} (f : Fin n → ℚ) (w : ℚ) : Prop :=
  ∃ (m : Fin 2048 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
      (t : Fin 2048 → ℚ) (c : Fin 2048 → ℕ → ℚ),
    (∀ j, 0 ≤ t j) ∧ (∀ j, t j ≤ 1) ∧
    (∀ j, (∑ k ∈ range 160, |c j k|) ≤ 625) ∧
    (∀ j (i : Fin (m j)), f (e ⟨j,i⟩) =
        poly 160 (c j) (((i.val:ℚ)+t j)/(m j))) ∧
    w = (∑ j, (m j:ℚ) * average innerRule (poly 160 (c j))) / n

theorem line_close {f : Fin side → ℚ} {w : ℚ} (h : LineRule f w) :
    |mean f-w| ≤ 1/10^150 := by
  obtain ⟨m,e,t,c,ht,hu,hc,hf,rfl⟩ := h
  have H := inner_sum f m e t c (show (0:ℚ) ≤ 0 from le_rfl) ht hu hc
    (fun j i => by rw [hf j i, sub_self, abs_zero])
  apply H.trans
  rw [Fintype.card_fin]
  decide +kernel

/-- Error propagation through the only exponents used in the test. -/
theorem power_close {x y : ℚ} {d : ℕ} (hd : d=1 ∨ d=2)
    (hy : |y| ≤ 10000) (he : |x-y| ≤ 1/10^150) :
    |x^d-y^d| ≤ 1/10^140 := by
  rcases hd with rfl|rfl
  · rw [pow_one,pow_one]
    exact he.trans (by norm_num)
  have ht : |x+y| ≤ 20001 := by
    have eq : x+y = (x-y)+2*y := by ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 2)]
    linarith only [he,hy]
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul ht he (abs_nonneg _) (by norm_num)).trans (by norm_num)

def SegmentMatch {m : ℕ} (t : ℚ) (v : Fin m → Fin side → ℚ) (a : Fin m → ℚ)
    (d : ℕ) (target : ℚ) : Prop :=
  ∃ (c : ℕ → ℚ) (k : Fin m),
    (∑ j ∈ range 427, |c j|) ≤ 10^12 ∧
    (∀ i, ∃ w, LineRule (v i) w ∧ |w + a i| ≤ 10000 ∧
      |(w+a i)^d - poly 427 c (((i.val:ℚ)+t)/m)| ≤ 1/10^136 +
        if i=k then 10^12 else 0) ∧
    |average outerRule (poly 427 c) - target| ≤ 1/10^136

theorem compressed {m : ℕ} {t : ℚ} {v : Fin m → Fin side → ℚ} {a : Fin m → ℚ}
    {d : ℕ} {target : ℚ} {f : Fin m → ℚ}
    (hd : d=1 ∨ d=2) (hf : ∀ i, f i = (mean (v i)+a i)^d)
    (h : SegmentMatch t v a d target) : Match t f target := by
  obtain ⟨c,k,hc,hw,hq⟩ := h
  refine ⟨c,k,hc,?_,hq⟩
  intro i
  obtain ⟨w,ok,small,near⟩ := hw i
  have b : |mean (v i)+a i-(w+a i)| ≤ 1/10^150 := by
    rw [add_sub_add_right_eq_sub]
    exact line_close ok
  rw [hf i]
  apply le_trans (abs_sub_le _ ((w+a i)^d) _)
  exact (add_le_add (power_close hd small b) near).trans (by
    rw [← add_assoc]
    exact add_le_add_left (by norm_num : (1:ℚ)/10^140+1/10^136 ≤ 11/10^136) _)

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.line_close
#print axioms AlphaBoard.Pieces.compressed

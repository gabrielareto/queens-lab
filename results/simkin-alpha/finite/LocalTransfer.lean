import Three
import Paired
import Panel
import PriceFold

/-! Compact rational tables, sampled on folded pieces. The assumptions
describe local approximants only. No global moment or price hypothesis
about the board enters the final implication. -/
namespace AlphaBoard.Pieces
open QD.Queens
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Data where
  r : List ℤ
  r2 : List ℤ
  p2 : List ℤ
  la : List ℤ
  lh : List ℤ

def price (d : Data) : ℚ :=
  5 - center d.r - 2/(side:ℚ) + 2*center d.la + 4*center d.lh

def Ready (d : Data) : Prop :=
  d.r.length = 128 ∧ d.r2.length = 128 ∧ d.p2.length = 256 ∧
  d.la.length = 64 ∧ d.lh.length = 128 ∧
  center d.r2 + tol ≤ 1/10^130 ∧
  2*(center d.p2 + tol) ≤ 1/(2*10^134) ∧
  (1000*(Rate129.mantissa:ℚ)+641)/10^131 ≤ price d - 7*tol ∧
  price d + 7*tol ≤ (1000*(Rate129.mantissa:ℚ)+643)/10^131

instance (d : Data) : Decidable (Ready d) := by unfold Ready; infer_instance

def Track {n b m : ℕ} (e : 2*b*m=n) (t : ℚ) (f : Fin n → ℚ) (xs : List ℤ) : Prop :=
  ∀ j : Fin (2*b), Match t (fun i => f (decom e (j,i))) (paired b xs j)

theorem track_mean {n b m : ℕ} {e : 2*b*m=n}
    (hb : 0 < b) (hm : 2^1016 ≤ m) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    {f : Fin n → ℚ} {xs : List ℤ} (hx : xs.length = b) (h : Track e t f xs) :
    |mean f-center xs| ≤ tol := by
  have H := panel_transfer e (by positivity) hm ht hu f (paired b xs) h
  have eq : mean (paired b xs) = center xs := paired_avg xs hx
  rwa [eq] at H

def plusSq (k : Fin (2*side-1)) : ℚ := (qdiagErr trial (.inr k))^2

theorem rowCount : 2*128*2^1016 = side := by decide +kernel
theorem diagCount : 2*256*2^1016 = 2*side := by decide +kernel
theorem axisCount : 2*64*2^1017 = side := by decide +kernel
theorem slantCount : 2*128*2^1017 = 2*side := by decide +kernel

/-- Axis samples are at midpoints. The sum diagonal index is k+1 in
grid units and is extended by one zero at the right boundary. -/
structure Fits (d : Data) : Prop where
  r : Track rowCount (1/2) (qrowErr trial) d.r
  r2 : Track rowCount (1/2) (fun i => (qrowErr trial i)^2) d.r2
  p2 : Track diagCount 1 (padded (n:=side) plusSq) d.p2
  la : Track axisCount (1/2) (axialLog trial) d.la
  lh : Track slantCount 1 (padded (n:=side) (diagLog trial)) d.lh

private theorem to_row {a : ℚ} (h : |mean (fun i => (qrowErr trial i)^2) - a| ≤ tol)
    (hu : a + tol ≤ 1/10^130) : rowSquare := by
  have h' := (sub_le_iff_le_add'.mp (abs_le.mp h).2).trans hu
  have hn : (0:ℚ) < side := Nat.cast_pos.mpr side_pos
  exact (div_le_iff₀ hn).mp h' |>.trans (by rw [mul_comm,mul_one_div])

private theorem to_diag {a : ℚ} (h : |mean (padded (n:=side) plusSq) - a| ≤ tol)
    (hu : 2*(a + tol) ≤ 1/(2*10^134)) : plusSquare := by
  have h' := sub_le_iff_le_add'.mp (abs_le.mp h).2
  rw [mean,padded_sum (n:=side),Nat.cast_mul,Nat.cast_ofNat] at h'
  have hn : (0:ℚ) < side := Nat.cast_pos.mpr side_pos
  have H := (div_le_iff₀ (by positivity : 0 < 2*(side:ℚ))).mp h'
  apply le_trans H
  exact (by ring : (a+tol)*(2*(side:ℚ)) = side*(2*(a+tol))).le.trans
    ((mul_le_mul_of_nonneg_left hu hn.le).trans (by rw [mul_one_div]))

private theorem to_price (d : Data)
    (r : |mean (qrowErr trial)-center d.r| ≤ tol)
    (a : |mean (axialLog trial)-center d.la| ≤ tol)
    (s : |mean (padded (n:=side) (diagLog trial))-center d.lh| ≤ tol)
    (hl : (1000*(Rate129.mantissa:ℚ)+641)/10^131 ≤ price d - 7*tol)
    (hu : price d + 7*tol ≤ (1000*(Rate129.mantissa:ℚ)+643)/10^131) :
    PriceBand trial := by
  have e : qvalue trial = 5 - mean (qrowErr trial) - 2/(side:ℚ) +
      2*mean (axialLog trial) + 4*mean (padded (n:=side) (diagLog trial)) :=
    price_fold side_pos axialData slantData
  rw [PriceBand,e]
  unfold price at hl hu
  rw [abs_le] at r a s
  constructor <;> linarith only [r.1,r.2,a.1,a.2,s.1,s.2,hl,hu]

theorem local_to_three (d : Data) (hd : Ready d) (f : Fits d) : Three := by
  obtain ⟨r,u,v,a,s,h₁,h₂,l,h⟩ := hd
  have large : 2^1016 ≤ (2:ℕ)^1017 := by decide +kernel
  exact ⟨to_row (track_mean (by decide) le_rfl (by norm_num) (by norm_num) u f.r2) h₁,
    to_diag (track_mean (by decide) le_rfl (by norm_num) le_rfl v f.p2) h₂,
    to_price d (track_mean (by decide) le_rfl (by norm_num) (by norm_num) r f.r)
      (track_mean (by decide) large (by norm_num) (by norm_num) a f.la)
      (track_mean (by decide) large (by norm_num) le_rfl s f.lh) l h⟩

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.local_to_three

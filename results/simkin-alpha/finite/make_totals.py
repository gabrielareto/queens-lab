"""Translate the four outward rationals from the full-degree replay."""
from pathlib import Path
src = Path(__file__).parent
records = [row.split() for row in (src/'full.txt').read_text().splitlines()]
assert [k for k,_ in records] == ['U','V','dual_lower','dual_upper']
body = '''import Check129

/-! The C++ totals as explicit rationals. Their comparison with the grid
is a separate obligation, recorded as Transfer below. -/
namespace AlphaBoard.Replay
open QD.Queens
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
'''
for key,value in records:
    a,b=value.split('/')
    assert a.isdigit() and b.isdigit() and b!='0'
    body+=f'def {key} : ℚ :=\n  {a} /\n  {b}\n'
body += '''
def delta : ℚ := 10^20 / side
def loss : ℚ := delta + 6/10^135

theorem numbers :
    U+delta ≤ 1/10^130 ∧
    2*V+delta ≤ 1/(2*10^134) ∧
    214^2*128*U ≤ (1/100000-delta)^2 ∧
    214^2*256*V ≤ (1/100000-delta)^2 ∧
    delta ≤ 1/100000 ∧
    (1000*(Rate129.mantissa:ℚ)+641)/10^131 ≤ dual_lower-loss ∧
    dual_upper+loss ≤ (1000*(Rate129.mantissa:ℚ)+643)/10^131 ∧
    dual_lower ≤ dual_upper := by decide +kernel

structure Transfer : Prop where
  rows : (∑ i, (qrowErr trial i)^2) ≤ (side:ℚ)*(U+delta)
  diags : (∑ k : Fin (2*side-1), (qdiagErr trial (.inr k))^2) ≤ (side:ℚ)*(2*V+delta)
  row : ∀ i, (|qrowErr trial i|-delta)^2 ≤ 214^2*128*U ∨ |qrowErr trial i| ≤ delta
  diag : ∀ k : Fin (2*side-1), (|qdiagErr trial (.inr k)|-delta)^2 ≤ 214^2*256*V ∨
    |qdiagErr trial (.inr k)| ≤ delta
  price : dual_lower-loss ≤ qvalue trial ∧ qvalue trial ≤ dual_upper+loss

private theorem restore {x y d a : ℚ} (h : (|x|-d)^2 ≤ y ∨ |x| ≤ d)
    (hy : y ≤ (a-d)^2) (hd : d ≤ a) : |x| ≤ a := by
  rcases h with t|t
  · have u : d ≤ a := hd
    by_contra! hbad
    nlinarith only [t,hy,mul_pos (sub_pos.mpr hbad)
      (show 0 < |x|-d+(a-d) by linarith only [u,hbad])]
  · exact t.trans hd

theorem transfer (h : Transfer) : Check := by
  obtain ⟨r,p,b,c,t,l,u,_⟩ := numbers
  have hn : (0:ℚ) ≤ side := Nat.cast_nonneg _
  refine ⟨⟨?_,?_,fun i => restore (h.row i) b t,fun k => restore (h.diag k) c t⟩,
    l.trans h.price.1,h.price.2.trans u⟩
  · exact h.rows.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left r hn)
  · exact h.diags.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left p hn)

theorem conditional (h : Transfer) : Rate129.Goal := conditional_digits (transfer h)
end AlphaBoard.Replay
#print axioms AlphaBoard.Replay.numbers
#print axioms AlphaBoard.Replay.conditional
'''
(src/'Totals129.lean').write_text(body)

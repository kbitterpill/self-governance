import CountSmall

/-!
# Uniform low-fraction margin

Only the scalar stopped comparison is used as an input; the arithmetic
in k and n is proved for every positive integer in the stated range.
-/
open Real
noncomputable section
namespace SelectionCounts

private theorem cubic_margin {z : ℝ} (hz : 0 < z) (hs : z ≤ 1/2) :
    0.008 < 0.153+0.060*z-(1-0.153*z)*(0.145*(1+1.20*z^2)) := by
  have h0 := sub_nonneg.mpr hs
  have hh : 0 < z * (0.0018405+0.147378*(1/2-z)+0.026622*(1/2-z)^2) := by positivity
  linarith only [hh]

private theorem large_arithmetic {L β z : ℝ}
    (hz : 0 < z) (hs : z ≤ 1/2) (hβ : 0 ≤ β) (hb : β < 1-(0.153+0.060*z)*z)
    (hL : L < 0.145*(1+1.20*z^2)) :
    0.008 < 0.153+0.060*z-β*L := by
  have hβ' : β ≤ 1-0.153*z := by nlinarith only [hb,sq_nonneg z]
  have hu := mul_le_mul_of_nonneg_left hL.le hβ
  have hv := mul_le_mul_of_nonneg_right hβ' (show 0 ≤ 0.145*(1+1.20*z^2) by positivity)
  linarith only [cubic_margin hz hs,hu,hv]

private theorem small_arithmetic {L β z : ℝ}
    (hz : 0.577 < z) (hβ : 0 ≤ β) (hb : β < 1-(0.153+0.060*z)*z)
    (hL : L < 0.190) : 0.018 < 0.153+0.060*z-β*L := by
  have hβ' : β ≤ 1-(0.153+0.060*0.577)*0.577 := by
    nlinarith only [hb,hz,sq_nonneg (z-0.577)]
  have hu := mul_le_mul_of_nonneg_left hL.le hβ
  linarith only [hu,hβ',hz]

theorem margin {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {β : ℝ} (hβ : 0 ≤ β) (hstop : 0.153+0.060/√k < √k*(1-β)) :
    0.008 < √k*(1-β)-β*low n k := by
  have hkn : k < n := by omega
  have hz := mesh_pos hk
  have hs : 0.153+0.060*mesh k < √k*(1-β) := by
    rw [mesh,mul_one_div]; exact hstop
  have hb : β < 1-(0.153+0.060*mesh k)*mesh k := by
    have he := mul_lt_mul_of_pos_right hs hz
    have hv : √k*(1-β)*mesh k = 1-β := by unfold mesh;field_simp
    rw [hv] at he
    linarith only [he]
  rcases lt_or_ge k 4 with hl|hl
  · have hv := small_arithmetic (mesh_small hk hl) hβ hb (first_three hk hl hkn)
    linarith only [hv,hs]
  · have hv := large_arithmetic hz (mesh_large hl) hβ hb (low_large hl h)
    linarith only [hv,hs]

end SelectionCounts

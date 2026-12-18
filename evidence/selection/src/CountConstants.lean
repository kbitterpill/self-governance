import CountLow

/-!
# Rational bounds used in the low-fraction estimate

All decimal comparisons reduce to inequalities in the rationals.
-/
open Real
noncomputable section
namespace SelectionCounts

theorem norm_lower : (2.506:ℝ) < √(2*π) := by
  have hb : (2.506:ℝ)^2 < 2*π := by linarith only [Real.pi_gt_d6]
  nlinarith only [hb,Real.sq_sqrt (by positivity : 0 ≤ 2*π),Real.sqrt_nonneg (2*π)]

theorem inset_le {k K r R : ℝ} (hp : 0 < K) (hk : K ≤ k)
    (hu : 1 ≤ R) (hr : R ≤ r) : inset k r ≤ inset K R := by
  have hk0 := hp.trans_le hk
  have hr0 : 0 < R := by linarith
  have hq : 0 < 1-1/(3*R) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  unfold inset
  apply add_le_add
  · apply add_le_add le_rfl
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have hb := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (4:ℝ))
        (by positivity : 0 < 9*K) (show 9*K ≤ 9*k by linarith)
      linarith only [hb]
    · have hb := one_div_le_one_div_of_le (by positivity : 0 < 3*R)
        (show 3*R ≤ 3*r by linarith)
      linarith only [hb]

theorem constants {n k : ℕ} (hk : 0 < k) (h : k < n) {A S K R : ℝ}
    (ha : frac n k ≤ A) (hs : 0 < S) (hs' : S^2 ≤ 1-A^2)
    (hK : 0 < K) (hk' : K ≤ k) (hR : 1 ≤ R) (hr' : R ≤ (↑(n-k):ℝ)) :
    coeff n k ≤ A/((1+S)*2.506) ∧
    extra n k ≤ (1+S)/S * inset K R := by
  have hf := frac_pos hk h
  have ha0 := hf.trans_le ha
  have hs0 := spread_pos hk h
  have hle : S ≤ spread n k := by
    have h1 := pow_le_pow_left₀ hf.le ha 2
    nlinarith only [h1,hs',spread_sq hk h,hs,hs0]
  constructor
  · unfold coeff
    refine div_le_div₀ ha0.le ha (by positivity) ?_
    exact mul_le_mul (by linarith only [hle] : 1+S ≤ 1+spread n k)
      norm_lower.le (by norm_num) (by positivity)
  · have hratio : (1+spread n k)/spread n k ≤ (1+S)/S := by
      rw [div_le_div_iff₀ hs0 hs]
      linarith only [hle]
    exact mul_le_mul hratio (inset_le hK hk' hR hr')
      (inset_pos (by positivity) (hR.trans hr')).le (by positivity)

theorem large_constants {n k : ℕ} (hk : 4 ≤ k) (h : 50*k ≤ 39*n) :
    coeff n k < 0.145 ∧ extra n k < 1.47 ∧ 0.27 < gain k := by
  have hkn : k < n := by omega
  have hr : 2 ≤ n-k := by omega
  have hk' : 0 < k := by omega
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 50*(k:ℝ) ≤ 39*n := by exact_mod_cast h
  have ha : frac n k ≤ 39/61 := by
    rw [frac,div_le_div_iff₀ (width_pos hkn) (by norm_num)]
    unfold width
    linarith only [hkn']
  obtain ⟨h1,h2⟩ := constants hk' hkn ha (by norm_num : 0 < (0.768:ℝ)) (by norm_num)
    (by norm_num) hk4 (by norm_num : (1:ℝ) ≤ 2)
    (show (2:ℝ) ≤ (↑(n-k):ℝ) by exact_mod_cast hr)
  refine ⟨h1.trans_lt (by norm_num), h2.trans_lt (by norm_num [inset]), ?_⟩
  have hu : (8:ℝ)/42 ≤ 2*k/(9*(k:ℝ)+6) := by field_simp; linarith only [hk4]
  have hv : (4:ℝ)/49 ≤ k/(12*(k:ℝ)+1) := by field_simp; linarith only [hk4]
  unfold gain
  linarith only [hu,hv]

theorem low_large {n k : ℕ} (hk : 4 ≤ k) (h : 50*k ≤ 39*n) :
    low n k < 0.145 * (1+1.20*mesh k^2) := by
  obtain ⟨hc,he,hd⟩ := large_constants hk h
  have hp := gain_pos (show 0 < k by omega)
  have hz := sq_nonneg (mesh k)
  have hz' := sq_nonneg (mesh k^2)
  have hkn : k < n := by omega
  have he0 := extra_pos (by omega : 0 < k) hkn
  rw [low,mul_div_assoc]
  refine mul_lt_mul_of_pos_of_nonneg' hc ?_ (by positivity) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right he.le hz
  have hh' := mul_le_mul_of_nonneg_right hd.le hz
  have hh'' := mul_nonneg hp.le hz'
  linarith only [hh,hh',hh'']

end SelectionCounts

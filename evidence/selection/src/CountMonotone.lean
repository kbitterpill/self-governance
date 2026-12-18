import CountMargin

/-!
# Horizon monotonicity of the explicit low-range bound
-/
open Real
noncomputable section
namespace SelectionCounts

theorem low_strictAnti {k n m : ℕ} (hk : 0 < k) (hn : k < n) (hm : n < m) :
    low m k < low n k := by
  have hkm := hn.trans hm
  have hw : width n k < width m k := by
    have hc : (n:ℝ) < m := by exact_mod_cast hm
    unfold width
    linarith
  have hf : frac m k < frac n k :=
    div_lt_div_of_pos_left (by positivity) (width_pos hn) hw
  have ha := frac_pos hk hkm
  have hb := frac_pos hk hn
  have hs : spread n k < spread m k := by
    apply Real.sqrt_lt_sqrt
    · nlinarith only [ha,hb,frac_lt hn]
    · nlinarith only [hf,ha]
  have hsp := spread_pos hk hn
  have hsq := spread_pos hk hkm
  have hc : coeff m k < coeff n k := by
    apply lt_of_lt_of_le (div_lt_div_of_pos_right hf
      (show 0 < (1+spread m k)*√(2*π) by positivity))
    exact div_le_div_of_nonneg_left hb.le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hs]) (by positivity))
  have hri : 1 ≤ (↑(n-k):ℝ) := by exact_mod_cast (show 1 ≤ n-k by omega)
  have hrj : (↑(n-k):ℝ) ≤ (↑(m-k):ℝ) := by exact_mod_cast (show n-k ≤ m-k by omega)
  have he : extra m k ≤ extra n k := by
    have h1 : (1+spread m k)/spread m k ≤ (1+spread n k)/spread n k := by
      rw [div_le_div_iff₀ hsq hsp]
      linarith only [hs]
    exact mul_le_mul h1 (inset_le (by positivity) le_rfl hri hrj)
      (inset_pos (by positivity) (hri.trans hrj)).le (by positivity)
  have hg := gain_pos hk
  have hex := extra_pos hk hkm
  have hc0 : 0 ≤ coeff n k := by unfold coeff; positivity
  apply div_lt_div_of_pos_right _ (by positivity : 0 < 1+gain k*mesh k^2)
  exact mul_lt_mul_of_pos_of_nonneg' hc
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (sq_nonneg (mesh k))))
    (by positivity) hc0

end SelectionCounts

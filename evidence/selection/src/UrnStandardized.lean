import UrnFourth
import UrnCoverage

/-!
# The cutoff moments in the manuscript's normalization

The position s is zero based. Each expectation is conditional on that
position, so the uniform mixture over positions is a finite average.
-/

open Real
noncomputable section
namespace SelectionUrn

def zScore (n k s j : ℕ) : ℝ :=
  n * (urnCut n k s j - (k:ℝ)/n) / √(scaleSq n k)

def vScore (n s : ℕ) : ℝ :=
  (n:ℝ)/(2*n-1:ℝ) * ((s:ℝ)/(2*n-s:ℝ))

private def factor (n k s : ℕ) : ℝ :=
  (n:ℝ)/((2*n-s:ℝ) * √(scaleSq n k))

theorem cutoff_center {n : ℕ} (hn : 0 < n) (k : ℕ) {s : ℕ} (hs : s < n) (j : ℕ) :
    urnCut n k s j - (k:ℝ)/n =
      -1 / (2*n-s:ℝ) * ((j:ℝ)-center (2*n) (2*k) s) := by
  have h : 2*n ≠ s := by omega
  have hd : (2*n-s:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  unfold urnCut cutoff center
  push_cast
  field_simp
  ring

theorem cutoff_mean {n k s : ℕ} (hk : k ≤ n) (hs : s < n) :
    urnAvg n k s (urnCut n k s) = (k:ℝ)/n := by
  have hn : 0 < n := by omega
  have hK : 2*k ≤ 2*n := by omega
  have ht : s ≤ 2*n := by omega
  apply sub_eq_zero.mp
  calc
    _ = urnAvg n k s (fun j => urnCut n k s j - (k:ℝ)/n) := by
      simp only [urnAvg, avg_sub, avg_const hK ht]
    _ = 0 := by
      have h := moment_one (K := 2*k) (by omega : 0 < 2*n) ht
      simp only [moment, pow_one] at h
      simp only [cutoff_center hn k hs, urnAvg, avg_mul, h, mul_zero]

private theorem z_moment {n k s : ℕ} (hs : s < n) (q : ℕ) :
    urnAvg n k s (fun j => (zScore n k s j)^q) =
      (-factor n k s)^q * moment (2*n) (2*k) s q := by
  have hn : 0 < n := by omega
  have he (j : ℕ) : zScore n k s j =
      -factor n k s * ((j:ℝ)-center (2*n) (2*k) s) := by
    rw [zScore, cutoff_center hn k hs]
    unfold factor
    rw [← div_div]
    ring
  simp only [he, mul_pow, urnAvg, avg_mul, moment]

theorem z_mean {n k s : ℕ} (hs : s < n) :
    urnAvg n k s (zScore n k s) = 0 := by
  have h := z_moment (k := k) hs 1
  rw [moment_one (by omega) (by omega), mul_zero] at h
  simpa only [pow_one] using h

theorem scaleSq_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < scaleSq n k := by
  have hn : 0 < n := by omega
  have hr : (0:ℝ) < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h)
  unfold scaleSq
  positivity

private theorem factor_variance {n k s : ℕ} (hk : 0 < k) (h : k < n) (hs : s < n) :
    (factor n k s)^2 * variance (2*n) (2*k) s = vScore n s := by
  have hn : 0 < n := by omega
  have hr : (0:ℝ) < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h)
  have hd : (0:ℝ) < 2*n-(s:ℝ) := sub_pos.mpr (by exact_mod_cast (show s < 2*n by omega))
  have hx : (0:ℝ) < 2*n-(1:ℝ) := sub_pos.mpr (by exact_mod_cast (show 1 < 2*n by omega))
  rw [factor, div_pow, mul_pow, Real.sq_sqrt (scaleSq_nonneg h.le),
      variance, coeff_formula (by omega : 0 < 2*n)]
  unfold scaleSq vScore
  push_cast
  field_simp

theorem z_second {n k s : ℕ} (hk : 0 < k) (h : k < n) (hs : s < n) :
    urnAvg n k s (fun j => (zScore n k s j)^2) = vScore n s := by
  rw [z_moment hs, neg_sq, moment_two (by omega) (by omega) (by omega),
      factor_variance hk h hs]

/-- The fourth centered moment estimate from the cutoff lemma. -/
theorem z_fourth {n k s : ℕ} (hn : 4 ≤ n) (hk : 0 < k) (h : k < n) (hs : s < n) :
    urnAvg n k s (fun j => (zScore n k s j)^4) ≤
      3 * (vScore n s)^2 + vScore n s / (scaleSq n k * (2 - (s:ℝ)/n)^2) := by
  have hn' : 0 < n := by omega
  have hsq : (factor n k s)^2 = 1 / (scaleSq n k * (2 - (s:ℝ)/n)^2) := by
    rw [factor, div_pow, mul_pow, Real.sq_sqrt (scaleSq_nonneg h.le)]
    have hd : (0:ℝ) < 2*n-(s:ℝ) := sub_pos.mpr (by exact_mod_cast (show s < 2*n by omega))
    have hv := scaleSq_pos hk h
    rw [show 2-(s:ℝ)/n=(2*n-s:ℝ)/n by field_simp]
    field_simp
  rw [z_moment hs]
  refine (mul_le_mul_of_nonneg_left
    (fourth_bound (by omega : 7 ≤ 2*n) (by omega : 2 ≤ 2*k) (by omega) (by omega : s < 2*n))
    (by positivity : 0 ≤ (-factor n k s)^4)).trans ?_
  rw [← factor_variance hk h hs]
  apply le_of_eq
  calc
    _ = 3 * ((factor n k s)^2 * variance (2*n) (2*k) s)^2 +
        (factor n k s)^2 * variance (2*n) (2*k) s * (factor n k s)^2 := by ring
    _ = _ := by rw [hsq]; ring

end SelectionUrn

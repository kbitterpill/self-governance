import CountLower
import CountUpper

/-!
# The two likelihood ratios

The product H is the scaled finite mass divided by the Poisson mass.
R is the ratio of the two tail derivatives. We work on the open
interval only, so neither endpoint requires division by a zero mass.
-/
open Real Set
noncomputable section
namespace SelectionCounts

def frac (n k : ℕ) : ℝ := (k:ℝ)/width n k

def scaled (n k : ℕ) (y : ℝ) : ℝ :=
  (1-frac n k)*mass n k (rate n k y)

def H (n k : ℕ) (y : ℝ) := scaled n k y / pm k y

def R (n k : ℕ) (y : ℝ) := H n k y * width n k ^ 2 / (width n k ^ 2 - y^2)

theorem frac_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < frac n k :=
  div_pos (by positivity) (width_pos h)

theorem frac_lt {n k : ℕ} (h : k < n) : frac n k < 1 :=
  (div_lt_one (width_pos h)).mpr (by linarith only [width_lt h])

theorem square_pos {n k : ℕ} {y : ℝ} (hy : 0 < y) (hu : y < width n k) :
    0 < width n k ^ 2 - y^2 := by nlinarith

theorem scaled_pos {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) (hu : y < width n k) :
    0 < scaled n k y := mul_pos (sub_pos.mpr (frac_lt h)) <|
  mass_pos h.le (rate_pos h hy) (rate_lt h hy.le hu)

theorem H_pos {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) (hu : y < width n k) :
    0 < H n k y := div_pos (scaled_pos h hy hu) (pm_pos _ hy)

theorem R_pos {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) (hu : y < width n k) :
    0 < R n k y :=
  div_pos (mul_pos (H_pos h hy hu) (pow_pos (width_pos h) _)) (square_pos hy hu)

theorem pm_deriv {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (pm k) (pm k y*((k:ℝ)-y)/y) y := by
  have hd := (((hasDerivAt_id' y).neg.exp).fun_mul
    (hasDerivAt_pow k y)).div_const (k.factorial:ℝ)
  convert hd using 1 <;> try rfl
  have hf := Nat.factorial_pos k
  simp only [pm,Pi.neg_apply]
  rw [show y^(k-1)=y^k/y by rw [eq_div_iff hy.ne',← pow_succ,Nat.sub_add_cancel hk]]
  field_simp
  ring

theorem scaled_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ}
    (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (scaled n k)
      (scaled n k y * ((k:ℝ)-y) / y * width n k ^ 2 / (width n k ^ 2-y^2)) y := by
  have hd := (mass_deriv hk h (rate_pos h hy) (rate_lt h hy.le hu)).comp y (rate_deriv h hy.le)
  convert hd.const_mul (1-frac n k) using 1 <;> try rfl
  have hm := width_pos h
  have hd' := sub_pos.mpr hu
  have hs : 1-rate n k y=(width n k-y)/(width n k+y) := by
    unfold rate
    field_simp
    ring
  rw [hs,scaled, sq_sub_sq]
  unfold rate
  field_simp
  unfold width
  ring

theorem H_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ}
    (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (H n k)
      (H n k y*y*((k:ℝ)-y)/(width n k ^ 2-y^2)) y := by
  have hp := pm_pos k hy
  have hs := square_pos hy hu
  have hd := (scaled_deriv hk h hy hu).div (pm_deriv hk hy) hp.ne'
  convert hd using 1 <;> try rfl
  unfold H
  field_simp
  ring

theorem R_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) {y : ℝ}
    (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (R n k)
      (R n k y*y*((k:ℝ)+2-y)/(width n k ^ 2-y^2)) y := by
  have hs := square_pos hy hu
  have hd := ((H_deriv hk h hy hu).mul_const (width n k ^ 2)).div
    (((hasDerivAt_id' y).fun_pow 2).const_sub (width n k ^ 2)) hs.ne'
  convert hd using 1 <;> try rfl
  unfold R
  norm_num
  field_simp
  ring

theorem cdf_deriv {n k : ℕ} (h : k < n) {p : ℝ} (hp : p < 1) :
    HasDerivAt (cdf n k) (-((n:ℝ)-k)*mass n k p/(1-p)) p := by
  cases n with
  | zero => omega
  | succ n =>
    have hl : k ≤ n := by omega
    have hq := sub_pos.mpr hp
    have hc : (n.choose k:ℝ) * ((n:ℝ)+1) =
        ((n+1).choose k:ℝ) * ((n:ℝ)+1-k) := by
      rw [← Nat.cast_succ,← Nat.cast_sub (by omega : k ≤ n+1)]
      exact_mod_cast Nat.choose_mul_succ_eq n k
    convert cdf_deriv_succ hl p using 1
    unfold mass
    rw [Nat.cast_succ,show n+1-k=n-k+1 by omega,pow_succ (1-p)]
    field_simp
    linear_combination p^k * hc

theorem gap_deriv {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) (hu : y < width n k) :
    HasDerivAt (gap n k) (pm k y * (1-R n k y)) y := by
  have hd := (cdf_deriv h (rate_lt h hy.le hu)).comp y (rate_deriv h hy.le)
  convert hd.fun_sub (pcdf_deriv k y) using 1 <;> try rfl
  have hm := width_pos h
  have hd' := sub_pos.mpr hu
  have hp := pm_pos k hy
  have hs : 1-rate n k y=(width n k-y)/(width n k+y) := by
    unfold rate
    field_simp
    ring
  unfold R H scaled frac
  rw [hs,sq_sub_sq]
  field_simp
  unfold width
  ring

end SelectionCounts

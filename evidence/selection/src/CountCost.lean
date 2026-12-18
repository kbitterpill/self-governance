import CountCorrection

/-!
# Transport from k to k + 2/3

The loss in log H has a cubic primitive majorant on this interval.
-/
open Real Set
noncomputable section
namespace SelectionCounts

def cost1 (n k : ℕ) : ℝ :=
  2*((k:ℝ)+4/9)/(9*(2*(↑(n-k):ℝ)-2/3)*(2*(n:ℝ)+2/3))

def cost (n k : ℕ) : ℝ := cost0 n k+cost1 n k

theorem rem_bound {n k : ℕ} (h : k < n) :
    0 < 2*(↑(n-k):ℝ)-2/3 := by
  have hr : (1:ℝ) ≤ (↑(n-k):ℝ) := by exact_mod_cast (show 1 ≤ n-k by omega)
  linarith

theorem cost_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < cost n k := by
  have := rem_bound h
  exact add_pos (cost0_pos hk h) (by unfold cost1; positivity)

private def major (n k : ℕ) (y : ℝ) :=
  log (H n k y) + ((k:ℝ)*(y-k)^2/2+(y-k)^3/3)/(width n k^2-upper k^2)

private theorem major_deriv {n k : ℕ} (hk : 0 < k) (h : k < n)
    {y : ℝ} (hy : y ∈ Icc (k:ℝ) (upper k)) :
    HasDerivAt (major n k)
    (y*(y-k)*(1/(width n k^2-upper k^2)-1/(width n k^2-y^2))) y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hym := hy.2.trans_lt (upper_lt h)
  have hp := H_pos h hy0 hym
  have hq := square_pos hy0 hym
  have hu := square_pos (upper_pos k) (upper_lt h)
  have hd := (H_deriv hk h hy0 hym).log hp.ne'
  have ht := (hasDerivAt_id' y).sub_const (k:ℝ)
  have h1 := ((ht.fun_pow 2).const_mul (k:ℝ)).div_const 2
  have h2 := (ht.fun_pow 3).div_const 3
  have h3 := (h1.fun_add h2).div_const (width n k^2-upper k^2)
  convert hd.fun_add h3 using 1 <;> try rfl
  norm_num
  field_simp
  ring

private theorem major_gain {n k : ℕ} (hk : 0 < k) (h : k < n) :
    0 ≤ major n k (upper k) - major n k k := by
  obtain ⟨y,hy,he⟩ := mvt (f := major n k)
    (g := fun y => y*(y-k)*(1/(width n k^2-upper k^2)-1/(width n k^2-y^2)))
    (upper_gt k) (fun _ ht => major_deriv hk h ht)
  have h0 : 0 < y := lt_trans (by positivity) hy.1
  have ha := sub_pos.mpr hy.1
  have hb := sub_pos.mpr (upper_gt k)
  have hc := square_pos (upper_pos k) (upper_lt h)
  have hd : width n k^2-upper k^2 ≤ width n k^2-y^2 := by nlinarith [hy.2]
  have hx := sub_nonneg.mpr (one_div_le_one_div_of_le hc hd)
  rw [he]
  positivity

private theorem major_top {n k : ℕ} (h : k < n) :
    major n k (upper k) = log (H n k (upper k))+cost1 n k := by
  have hd : width n k^2-upper k^2 =
      (2*(↑(n-k):ℝ)-2/3)*(2*(n:ℝ)+2/3) := by
    rw [Nat.cast_sub h.le,width,upper]
    ring
  rw [major, hd,show upper k-(k:ℝ)=2/3 by unfold upper; ring, cost1]
  congr 1
  simp only [div_mul_eq_div_div]
  ring

theorem H_upper_lower {n k : ℕ} (hk : 0 < k) (h : k < n) :
    spread n k * exp (-cost n k) ≤ H n k (upper k) := by
  have hu := H_pos h (upper_pos k) (upper_lt h)
  have hs := spread_pos hk h
  have he := major_gain hk h
  have hb : major n k k = log (H n k k) := by simp [major]
  rw [major_top h,hb] at he
  have hh := H_central_lower hk h
  have hl := Real.log_le_log (show 0 < spread n k*exp (-cost0 n k) by positivity) hh.le
  rw [Real.log_mul hs.ne' (by positivity),Real.log_exp] at hl
  rw [← Real.log_le_log_iff (by positivity) hu,
      Real.log_mul hs.ne' (by positivity), Real.log_exp,cost]
  linarith only [he,hl]

theorem massDiff_increases {n k : ℕ} (hk : 0 < k) (h : k < n)
    {y : ℝ} (hl : (k:ℝ) < y) (hu : y < upper k) :
    massDiff n k y < massDiff n k (upper k) := by
  have hy : 0 < y := lt_trans (by positivity) hl
  obtain ⟨x,hx,he⟩ := mvt (f := massDiff n k)
    (g := fun x => (pm k x*(1-R n k x))*((k:ℝ)-x)/x) hu
    (fun _ ht => massDiff_deriv hk h (hy.trans_le ht.1) (ht.2.trans_lt (upper_lt h)))
  have hx0 := hy.trans hx.1
  have hkx := hl.trans hx.1
  have hxm := hx.2.trans (upper_lt h)
  have hr := (R_central hk h).trans (R_rises hk h (by positivity) hkx hxm
    (by unfold upper at hx; linarith [hx.2]))
  apply sub_pos.mp
  rw [he]
  exact mul_pos (sub_pos.mpr hu) <| div_pos
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pm_pos k hx0) (sub_neg.mpr hr))
      (sub_neg.mpr hkx)) hx0

end SelectionCounts

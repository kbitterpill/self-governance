import BlockData
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities

/-!
A scalar inequality for the incentive constraint at the bend.
We compare the two power gaps first at the equality of the price
bounds, then on either side by finite differences and scaling.
-/
noncomputable section
open Set
namespace GlobalStrictSaving.Market
namespace BendScalar
variable {s m z t u v r : ℝ}

private def gap (s x : ℝ) : ℝ := x^s-x

private lemma powers (hp : 0 < t) (s : ℝ) : t^s*t^(1-s)=t := by
  rw [← Real.rpow_add hp,show s+(1-s)=1 by ring,Real.rpow_one]

private lemma tangent (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) :
    t^s ≤ 1 + s*(t-1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hs.le (sub_nonneg.mpr hs1.le)
    ht.le (show (0:ℝ) ≤ 1 from zero_le_one) (by ring)
  rw [Real.one_rpow, mul_one] at h
  linarith only [h]

private lemma below_pow (hs1 : s < 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ≤ t^s := by
  have he := Real.rpow_le_rpow_of_exponent_ge ht ht1 hs1.le
  rwa [Real.rpow_one] at he

private lemma gap_nonneg (hs1 : s < 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ gap s t := sub_nonneg.mpr (below_pow hs1 ht ht1)

private lemma factor_gap (ht : 0 < t) (s : ℝ) :
    gap s t = t^s*(1-t^(1-s)) := by
  unfold gap
  rw [mul_sub, mul_one, powers ht]

private lemma product (hu : 0 < u) (hv : 0 < v) :
    gap s (u*v) = u^s*gap s v + v*gap s u := by
  unfold gap
  rw [Real.mul_rpow hu.le hv.le]
  ring

private lemma log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  linarith only [h]

/-- Multiplying the useful logarithm bound by s avoids division by s. -/
private lemma log_bound (hs : 0 < s) (hs1 : s < 1) :
    (s^2-1)/2 ≤ s*Real.log s := by
  let F (x : ℝ) := 1-x*x + 2*(x * Real.log x)
  let D (x : ℝ) := 2 * (1-x+Real.log x)
  have hd (x : ℝ) (hx : x ∈ Icc s 1) : HasDerivAt F (D x) x := by
    have hp := hs.trans_le hx.1
    have a := hasDerivAt_id' x
    have der := ((a.mul a).const_sub 1).add ((a.mul
      (Real.hasDerivAt_log hp.ne')).const_mul 2)
    convert der using 1 <;> try rfl
    unfold D
    rw [mul_inv_cancel₀ hp.ne']
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F D hs1
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hle : D x ≤ 0 := by
    unfold D
    linarith only [Real.log_le_sub_one_of_pos (hs.trans hx.1)]
  have hn := (div_le_iff₀ (sub_pos.mpr hs1)).mp (he ▸ hle : (F 1 - F s)/(1-s) ≤ 0)
  have hfv : F 1 ≤ F s := by linarith only [hn]
  unfold F at hfv
  rw [Real.log_one] at hfv
  linarith only [hfv]

/-- If w^(1-s) is at least s, the power of twice w is at least one half. -/
private lemma double_pow (hs : 0 < s) (hs1 : s < 1) (hu : 0 < u)
    (hb : s ≤ u^(1-s)) : 1 ≤ 2*(2*u)^s := by
  have h := Real.log_le_log hs hb
  rw [Real.log_rpow hu] at h
  have hp : 0 < (2:ℝ) := by norm_num
  have hq := mul_pos hp hu
  apply (Real.log_le_log_iff zero_lt_one (mul_pos hp (Real.rpow_pos_of_pos hq s))).mp
  rw [Real.log_mul hp.ne' (Real.rpow_pos_of_pos hq s).ne', Real.log_rpow hq,
      Real.log_mul hp.ne' hu.ne',Real.log_one]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs1)
  have ht : 0 ≤ 1-s*s := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h hs.le,
    mul_le_mul_of_nonneg_left log_two ht,log_bound hs hs1]


/-- A symmetric secant of the power lies above the midpoint derivative.
Apply the mean value theorem to the difference at symmetric arguments. -/
private lemma symmetric (hs : 0 < s) (hs1 : s < 1)
    (hv : 0 < v) (hvu : v < u) :
    2*s*u^(s-1)*v ≤ (u+v)^s-(u-v)^s := by
  let F (t : ℝ) := (u+t)^s-(u-t)^s
  let D (t : ℝ) := s*((u+t)^(s-1)+(u-t)^(s-1))
  have hu := hv.trans hvu
  have hk {t : ℝ} (ht : t ∈ Icc 0 v) : 0 < u+t ∧ 0 < u-t :=
    ⟨add_pos_of_pos_of_nonneg hu ht.1,sub_pos.mpr (ht.2.trans_lt hvu)⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 v) : HasDerivAt F (D t) t := by
    have a := hasDerivAt_id' t
    have h1 := (a.const_add u).rpow_const (p:=s) (Or.inl (hk ht).1.ne')
    have h2 := (a.const_sub u).rpow_const (p:=s) (Or.inl (hk ht).2.ne')
    convert h1.sub h2 using 1 <;> try rfl
    unfold D
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F D hv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hx' := hk (Ioo_subset_Icc_self hx)
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hx'.1 hx'.2)
    (show (u+x)*(u-x) ≤ u*u by nlinarith [sq_nonneg x]) (sub_nonpos.mpr hs1.le)
  rw [Real.mul_rpow hu.le hu.le, Real.mul_rpow hx'.1.le hx'.2.le] at hp
  have hab : 2*u^(s-1) ≤ (u+x)^(s-1)+(u-x)^(s-1) := by
    apply (sq_le_sq₀ (by positivity)
      (add_nonneg (Real.rpow_nonneg hx'.1.le _) (Real.rpow_nonneg hx'.2.le _))).mp
    linarith only [hp,sq_nonneg ((u+x)^(s-1)-(u-x)^(s-1))]
  have hb : 2*s*u^(s-1) ≤ D x := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hab hs.le]
  rw [he] at hb
  have h := (le_div_iff₀ (sub_pos.mpr hv)).mp hb
  simpa [F] using h

private lemma secant (hs : 0 < s) (hs1 : s < 1)
    (hz : 0 < z) (hz1 : z < 1) :
    s ≤ ((1-z^s)/(1-z))*((1+z)/2)^(1-s) := by
  let u := (1+z)/2
  let v := (1-z)/2
  have hv : 0 < v := by unfold v; linarith
  have hvu : v < u := by unfold v u; linarith
  have hu := hv.trans hvu
  have he := symmetric hs hs1 hv hvu
  rw [show u+v = 1 by unfold u v; ring,
    show u-v = z by unfold u v; ring,Real.one_rpow] at he
  change _ ≤ _ * u^(1-s)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hz1)).mpr
  calc
    _ = (2*s*u^(s-1)*v)*u^(1-s) := by
      rw [show 2*s*u^(s-1)*v*u^(1-s) =
        2*s*v*(u^(s-1)*u^(1-s)) by ring,
        ← Real.rpow_add hu,show s-1+(1-s)=0 by ring,Real.rpow_zero]
      unfold v
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hu.le _)


private lemma secant_le_pow (hs : 0 < s) (hs1 : s < 1)
    (hz : 0 < z) (hz1 : z < 1) : s ≤ (1-z^s)/(1-z) := by
  apply (le_div_iff₀ (sub_pos.mpr hz1)).mpr
  linarith only [tangent hs hs1 hz]

/-- At the point where the price branches meet, use the midpoint
derivative and the logarithm estimate together. -/
private lemma root_estimate (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r)
    (hz : 0 < z) (hz1 : z < 1) (he : r^(1-s) = (1-z^s)/(1-z)) :
    1 ≤ 2*(r^s*(1+r^(1-s)*z)) := by
  have hp : 0 < (1+z)/2 := by positivity
  have h := secant hs hs1 hz hz1
  rw [← he, ← Real.mul_rpow hr.le hp.le] at h
  have hd := double_pow hs hs1 (mul_pos hr hp) h
  have hh := secant_le_pow hs hs1 hz hz1
  rw [← he] at hh
  have h1z : 0 < 1+z := by positivity
  have he' : (1+z)^s ≤ 1 + r^(1-s)*z := by
    linarith only [tangent hs hs1 h1z,mul_le_mul_of_nonneg_right hh hz.le]
  rw [show 2*(r*((1+z)/2))=r*(1+z) by ring,Real.mul_rpow hr.le h1z.le] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg hr.le s)) (by norm_num))

private lemma root_gap (hs : 0 < s) (hs1 : s < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hz : 0 < z) (hz1 : z < 1)
    (he : r^(1-s) = (1-z^s)/(1-z)) :
    gap s (r*z) ≤ 2*gap s (r*(r*z)) := by
  have hp := (eq_div_iff (sub_pos.mpr hz1).ne').mp he
  have ha : r*(1-z) = r^s*(1-z^s) := by
    rw [← hp,← mul_assoc,powers hr s]
  have eq : gap s (r*(r*z)) = (r^s+r*z)*gap s (r*z) := by
    unfold gap
    rw [Real.mul_rpow hr.le (mul_pos hr hz).le,Real.mul_rpow hr.le hz.le]
    linarith only [congrArg (fun w : ℝ => r*z*w) ha]
  have hg := gap_nonneg hs1 (mul_pos hr hz)
    (mul_le_one₀ hr1 hz.le hz1.le)
  have ht := root_estimate hs hs1 hr hz hz1 he
  rw [mul_add,mul_one,← mul_assoc,powers hr s] at ht
  rw [eq,← mul_assoc]
  exact le_mul_of_one_le_left hg ht

private lemma sign_gap (hm : 0 < m) (ht : 0 < t) (s : ℝ) :
    gap s t ≤ 2*gap s (m*t) ↔ 1-2*m^s ≤ (1-2*m)*t^(1-s) := by
  rw [← sub_nonneg,← sub_nonneg (b:=1-2*m^s)]
  have eq : 2*gap s (m*t)-gap s t =
      t^s*((1-2*m)*t^(1-s) - (1-2*m^s)) := by
    unfold gap
    rw [Real.mul_rpow hm.le ht.le]
    have h := powers ht s
    linarith only [h,congrArg (fun w : ℝ => m*w) h]
  rw [eq]
  exact mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos ht s)


/-- The only difficult range lies below the half-power threshold.
Here a lower bound on the secant of the power controls the ratio. -/
private lemma small_power (hs : 0 < s) (hs1 : s < 1)
    (hm : 0 < m) (hsm : 2*m^s ≤ 1) :
    m^(1-s)*m^(1-s) ≤ s := by
  have hp : 0 < (2:ℝ) := by norm_num
  have hm' := Real.rpow_pos_of_pos hm s
  have h := Real.log_le_log (mul_pos hp hm') hsm
  rw [Real.log_mul hp.ne' hm'.ne',Real.log_one,Real.log_rpow hm] at h
  have ha := Real.rpow_pos_of_pos hm (1-s)
  apply (Real.log_le_log_iff (mul_pos ha ha) hs).mp
  rw [Real.log_mul ha.ne' ha.ne',Real.log_rpow hm]
  apply le_of_mul_le_mul_left _ hs
  have hh := sub_nonneg.mpr hs1.le
  linarith only [mul_le_mul_of_nonneg_left h hh,
    mul_le_mul_of_nonneg_left log_two hh,log_bound hs hs1,sq_nonneg (1-s)]

private lemma secant_small (hs : 0 < s) (hs1 : s < 1)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m)
    (ht : 0 < t) (htm : t ≤ m) (hsm : 2*m^s ≤ 1) :
    (m-r)*t^(1-s) ≤ m^s-r^s := by
  have hg := sub_pos.mpr hs1
  have hp := Real.rpow_pos_of_pos hm (1-s)
  have hq : m^(1-s)*t^(1-s) ≤ s := by
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htm hg.le)
      hp.le).trans (small_power hs hs1 hm hsm)
  have ha := tangent hs hs1 (div_pos hr hm)
  rw [Real.div_rpow hr.le hm.le] at ha
  have hj := (div_le_iff₀ (Real.rpow_pos_of_pos hm s)).mp ha
  have hf : r^s*m^(1-s) ≤ m+s*(r-m) := by
    calc
      _ ≤ ((1+s*(r/m-1))*m^s)*m^(1-s) :=
        mul_le_mul_of_nonneg_right hj hp.le
      _ = _ := by
        rw [mul_assoc, powers hm s]
        field_simp
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul (m^s),powers hm s]
  linarith only [hf,mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hrm)]

private lemma after_root (hs : 0 < s) (hs1 : s < 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1)
    (hr : 0 < r) (hrm : r ≤ m)
    (hg : gap s (r*z) ≤ 2*gap s (r*(r*z))) :
    gap s (m*z) ≤ 2*gap s (m*(m*z)) := by
  have ht := mul_pos hm hz
  rcases le_total 1 (2*m^s) with h|h
  · have ha := gap_nonneg hs1 ht (mul_le_one₀ hm1 hz.le hz1)
    have hb := gap_nonneg hs1 hm hm1
    rw [product hm ht]
    linarith only [le_mul_of_one_le_left ha h,mul_nonneg ht.le hb]
  · rw [sign_gap hr (mul_pos hr hz)] at hg
    rw [sign_gap hm ht]
    have hsmall := secant_small hs hs1 hm hr hrm ht
      (mul_le_of_le_one_right hm.le hz1) h
    have hl : 0 ≤ 1-2*r := by linarith only [hrm,below_pow hs1 hm hm1,h]
    have hmono := Real.rpow_le_rpow (mul_pos hr hz).le
      (mul_le_mul_of_nonneg_right hrm hz.le) (sub_nonneg.mpr hs1.le)
    linarith only [hsmall,hg,mul_le_mul_of_nonneg_left hmono hl]


/-- Shrinking a growth factor by a multiplies the main term by
a^(2s). The error in this bound is paid for by the price premium. -/
private lemma shrink_gap (hs : 0 < s) (hs1 : s < 1)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    gap s (a*t) ≤ a^s*a^s*gap s t + (1-a^(1-s)) := by
  have hg := sub_pos.mpr hs1
  have hap := Real.rpow_le_one ha.le ha1 hs.le
  have hgp := Real.rpow_le_one ha.le ha1 hg.le
  have h1 : a^s*(1-a^s) ≤ 1-a :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hap) hap).trans
      (sub_le_sub_left (below_pow hs1 ha ha1) 1)
  have h2 : gap s t ≤ (1-s)*(1-t) := by
    unfold gap
    linarith only [tangent hs hs1 ht]
  have h3 : (1-a)*(1-s) ≤ 1-a^(1-s) := by
    linarith only [tangent hg (by linarith : 1-s < 1) ha]
  have h4 : gap s a ≤ 1-a^(1-s) := by
    rw [factor_gap ha]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hgp) hap
  have h5 : a^s*(1-a^s)*gap s t ≤ (1-a^(1-s))*(1-t) :=
    calc
      _ ≤ (1-a)*((1-s)*(1-t)) :=
        mul_le_mul h1 h2 (gap_nonneg hs1 ht ht1) (sub_nonneg.mpr ha1)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr ht1)
  rw [product ha ht]
  linarith only [h5,mul_le_mul_of_nonneg_left h4 ht.le]

private lemma before_root (hs : 0 < s) (hs1 : s < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hg : gap s (r*z) ≤ 2*gap s (r*(r*z))) :
    gap s (a*r*z) ≤ 2*gap s (a*r*(a*r*z)) + (r^(1-s)/(a*r)^(1-s)-1) := by
  have ht := mul_pos hr hz
  have hgap := shrink_gap hs hs1 ha ha1 ht (mul_le_one₀ hr1 hz.le hz1)
  have hprice : 1-a^(1-s) ≤ r^(1-s)/(a*r)^(1-s)-1 := by
    rw [le_sub_iff_add_le, Real.mul_rpow ha.le hr.le]
    apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hr _))).mpr
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (Real.rpow_nonneg hr.le _)
    linarith only [sq_nonneg (1-a^(1-s))]
  have hb : a^s*a^s*gap s (r*(r*z)) ≤ gap s (a*r*(a*r*z)) := by
    have haa := mul_pos ha ha
    have hk := mul_pos hr ht
    rw [show a*r*(a*r*z) = (a*a)*(r*(r*z)) by ring,
      product haa hk, Real.mul_rpow ha.le ha.le]
    exact le_add_of_nonneg_right (mul_nonneg hk.le
      (gap_nonneg hs1 haa (mul_le_one₀ ha1 ha.le ha1)))
  rw [← mul_assoc a r z] at hgap
  have hp := Real.rpow_nonneg ha.le s
  linarith only [hgap,hprice,hb,mul_le_mul_of_nonneg_left hg (mul_nonneg hp hp)]


end BendScalar

open BendScalar in
/-- Scalar comparison paying for the second segment of a saving block. -/
theorem bend_scalar {s m z : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hm : 0 < m) (hm1 : m < 1)
    (hz : 0 < z) (hz1 : z < 1) :
    max 1 (((1-z^s)/(1-z))/m^(1-s)) - 1 +
      2*((m*(m*z))^s - m*(m*z)) - ((m*z)^s - m*z) ≥ 0 := by
  let C := (1-z^s)/(1-z)
  let r := C^((1-s)⁻¹)
  have hp := sub_pos.mpr hs1
  have hC : 0 < C := hs.trans_le (secant_le_pow hs hs1 hz hz1)
  have hC1 : C ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hz1)).mpr
    linarith only [below_pow hs1 hz hz1.le]
  have hr : 0 < r := Real.rpow_pos_of_pos hC _
  have hr1 : r ≤ 1 := Real.rpow_le_one hC.le hC1 (inv_nonneg.mpr hp.le)
  have he : r^(1-s) = C := Real.rpow_inv_rpow hC.le hp.ne'
  have hg := root_gap hs hs1 hr hr1 hz hz1 he
  change 0 ≤ max 1 (C/m^(1-s)) - 1 + 2*BendScalar.gap s (m*(m*z)) - BendScalar.gap s (m*z)
  rcases le_total r m with h|h
  · have hh := after_root hs hs1 hm hm1.le hz hz1.le hr h hg
    linarith only [hh,le_max_left (1:ℝ) (C/m^(1-s))]
  · have hh := before_root hs hs1 hr hr1 hz hz1.le (div_pos hm hr)
      ((div_le_one hr).mpr h) hg
    rw [div_mul_cancel₀ _ hr.ne',he] at hh
    linarith only [hh,le_max_right (1:ℝ) (C/m^(1-s))]

#print axioms bend_scalar

end GlobalStrictSaving.Market

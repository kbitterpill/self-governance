import BendEnergy
import BendSlope
import BendScalar

/-!
Comparing the first-root slope with the cost of a move past the pivot.
A concave function attains its minimum at an endpoint. The auxiliary
scalar inequality accounts for the endpoint that can otherwise be too low.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Turning
variable {P : Market} {m x : ℝ}

/-- Clear the square in (L8), leaving a lower bound linear in v-w. -/
private lemma expand {Q v w L S : ℝ} (hq : 1 < Q)
    (hv : 0 < v) (hv1 : v < 1) (hw : w < v) (hl : 1 ≤ L)
    (h : L*(Q-w)^2 ≤ S*(Q-v)^2) :
    Q*L+2*(v-w) ≤ Q*S := by
  have hq0 := zero_lt_one.trans hq
  have hy := sub_pos.mpr (hv1.trans hq)
  have hlo : Q-v ≤ Q*L := (sub_le_self _ hv.le).trans (le_mul_of_one_le_right hq0.le hl)
  have hlin := mul_le_mul_of_nonneg_left hlo (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hw.le)) hy.le)
  have hs := mul_nonneg (mul_nonneg hq0.le (zero_le_one.trans hl)) (sq_nonneg (v-w))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
  linarith only [mul_le_mul_of_nonneg_left h hq0.le,hlin,hs]

lemma gap_endpoint (P : Market) {a b y : ℝ} (ha : 0 ≤ a)
    (h : a < b) (hay : a ≤ y) (hyb : y ≤ b) :
    min (a^P.d-a) (b^P.d-b) ≤ y^P.d-y := by
  let u := (b-y)/(b-a)
  let v := (y-a)/(b-a)
  let r := min (a^P.d-a) (b^P.d-b)
  have hb := ha.trans h.le
  have hp := sub_pos.mpr h
  have hu := div_nonneg (sub_nonneg.mpr hyb) hp.le
  have hv := div_nonneg (sub_nonneg.mpr hay) hp.le
  have sum : u+v=1 := by unfold u v; field_simp; ring
  have mix : u*a+v*b=y := by unfold u v; field_simp; ring
  have hc := (Real.strictConcaveOn_rpow P.d_pos P.d_lt).concaveOn.2
    (show a ∈ Ici (0:ℝ) from ha) (show b ∈ Ici (0:ℝ) from hb) hu hv sum
  change u*(a^P.d)+v*(b^P.d) ≤ (u*a+v*b)^P.d at hc
  rw [mix] at hc
  have h₁ : r ≤ a^P.d-a := min_le_left _ _
  have h₂ : r ≤ b^P.d-b := min_le_right _ _
  calc
    _ = (u+v)*r := by rw [sum,one_mul]
    _ ≤ _ := by linarith only [mix,hc,mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hv]


/-- Either endpoint for the concavity comparison suffices. -/
private lemma afford_gap (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ = P.η*P.R) (low : P.η*P.B ≤ 1-P.δ)
    {w : ℝ} (hw1 : m*(m/P.R) ≤ w) (hwm : w ≤ m) :
    P.δ*m^P.d - m/P.R ≤ (1-P.δ)/(P.η*P.B) - 1 + 2*(w^P.d-w) := by
  let z := 1/P.R
  let L := (1-P.δ)/(P.η*P.B)
  have hR := P.return_pos
  have hz : 0 < z := div_pos zero_lt_one hR
  have hz1 : z < 1 := (div_lt_one hR).mpr P.return_gt
  have hz2 : P.δ < z^P.d := by
    rw [show z=1/P.R from rfl, Real.div_rpow zero_le_one hR.le, Real.one_rpow,
      lt_div_iff₀ (Real.rpow_pos_of_pos hR P.d)]
    exact P.finite
  have hηB : (1-z)*m^P.γ = P.η*P.B := by
    rw [hp]
    unfold z B
    field_simp
  have hL : 1 ≤ L := (one_le_div (mul_pos P.η_pos P.B_pos)).mpr low
  have hL' : max 1 (((1-z^P.d)/(1-z))/m^(1-P.d)) ≤ L := by
    refine max_le hL ?_
    rw [show 1-P.d=P.γ by unfold d; ring, div_div, hηB]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hz2.le _) (mul_pos P.η_pos P.B_pos).le
  have pm := Real.rpow_pos_of_pos hm P.d
  have h1 : P.δ*m^P.d - m*z ≤ m^P.d-m := by
    have v : (1-z)*m^P.γ ≤ 1-P.δ := hηB.trans_le low
    have t := mul_le_mul_of_nonneg_right v pm.le
    rw [mul_assoc,power_product P hm] at t
    linarith only [t]
  have h2 : P.δ*m^P.d - m*z ≤ (m*z)^P.d-m*z := by
    rw [Real.mul_rpow hm.le hz.le]
    exact sub_le_sub_right ((mul_le_mul_of_nonneg_right hz2.le pm.le).trans_eq (mul_comm _ _)) _
  have hmw : m*z = m/P.R := by unfold z;ring
  have hmt := mul_pos hm hz
  have hmt1 := mul_lt_one_of_nonneg_of_lt_one_left hm.le hm1 hz1.le
  have hmw1 : m*(m*z) ≤ w := by rw [hmw]; exact hw1
  have hconc := gap_endpoint P (mul_pos hm hmt).le (mul_lt_of_lt_one_right hm hmt1) hmw1 hwm
  rw [← hmw]
  have hscalar := bend_scalar P.d_pos P.d_lt hm hm1 hz hz1
  rcases le_total ((m*(m*z))^P.d-m*(m*z)) (m^P.d-m) with ha|ha
  · rw [min_eq_left ha] at hconc
    change _ ≤ L - 1 + 2*(w^P.d-w)
    linarith only [h2,hscalar,hconc,hL']
  · rw [min_eq_right ha] at hconc
    change _ ≤ L - 1 + 2*(w^P.d-w)
    linarith only [h1,hL,hconc,Real.self_lt_rpow_of_lt_one hm hm1 P.d_lt]


/-- The derivative condition at a zero reached from below implies the
required relative bound for the continuation slope. -/
theorem ratio_bound (hx : 1 < x) (hxR : x < P.R) (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ = P.η*P.R) (low : P.η*P.B ≤ 1-P.δ) (active : P.R - m*P.B < x)
    (h0 : P.normGain m x = 0) (hl : ∀ᶠ y in 𝓝[<] x, P.normGain m y < 0) :
    1 < P.bendRatio m x ∧ 1 + P.δ*m^P.d ≤ (1+m/P.R)*(P.bendRatio m x)^P.γ := by
  let Q := 1+m/P.R
  let w := Q/((1-x/P.R^2)/(1-x/P.R))
  let L := (1-P.δ)/(P.η*P.B)
  have hQ : 1 < Q := lt_add_of_pos_right _ (div_pos hm P.return_pos)
  have hQ0 := zero_lt_one.trans hQ
  have hL : 1 ≤ L := (one_le_div (mul_pos P.η_pos P.B_pos)).mpr low
  obtain ⟨hw,hwm,hE⟩ := energy hx hxR hm hp active h0 hl
  change 0 < w at hw
  change w < m at hwm
  change L*(Q-w)^2 ≤ (P.bendRatio m x)^P.γ*(Q-w^P.d)^2 at hE
  have hw1 := hwm.trans hm1
  have hgap := Real.self_lt_rpow_of_lt_one hw hw1 P.d_lt
  have hpow := expand hQ (Real.rpow_pos_of_pos hw P.d)
    (Real.rpow_lt_one hw.le hw1 P.d_pos) hgap hL hE
  have hLQ := le_mul_of_one_le_right hQ0.le hL
  have hr : 1 < P.bendRatio m x := by
    by_contra! h
    have hp0 : 0 < P.bendRatio m x :=
      div_pos (mul_pos (zero_lt_one.trans hx) hw) (sq_pos_of_pos hm)
    have ht := mul_le_of_le_one_right hQ0.le (Real.rpow_le_one hp0.le h P.gamma_pos.le)
    linarith only [ht,hpow,hLQ,hgap]
  have hwlo : m*(m/P.R) ≤ w := by
    have hr' : m^2 < x*w := (one_lt_div (sq_pos_of_pos hm)).mp hr
    rw [← mul_div_assoc,div_le_iff₀ P.return_pos,mul_comm w]
    rw [← sq]
    exact (hr'.trans (mul_lt_mul_of_pos_right hxR hw)).le
  have gap := afford_gap hm hm1 hp low hwlo hwm.le
  have hmul := mul_nonneg (sub_nonneg.mpr hQ.le) (sub_nonneg.mpr hL)
  change P.δ*m^P.d - m/P.R ≤ L-1 + 2*(w^P.d-w) at gap
  change _ ∧ _ ≤ Q*(P.bendRatio m x)^P.γ
  exact ⟨hr,by linarith only [hmul,hpow,gap,show Q=1+m/P.R from rfl]⟩

#print axioms ratio_bound
end Turning
end GlobalStrictSaving.Market

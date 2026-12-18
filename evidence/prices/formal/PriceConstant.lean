import Equalizer
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PriceGrid
set_option maxHeartbeats 650000


lemma first (q : ℕ) {t : ℝ} (h : t ∈ Icc 0 1) :
    H q t = 1 + ∫ x in (0:ℝ)..t, H q x := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=H q)
    (f':=H q) h.1 (contH q).continuousOn
    (fun _ hx => derivHfirst q (hx.2.trans_le h.2)) ((contH q).intervalIntegrable _ _)
  rw [eq,zeroH]
  ring

/-- The particular continuation used in the proof satisfies the uniform
renewal equation on every part of the interval that enters the theorem. -/
theorem uniformRenewal (q : ℕ) {t : ℝ} (h : t ∈ Icc 0 (q:ℝ)) :
    H q t = 1 + ∫ x in (max 0 (t-1))..t, H q x := by
  rcases le_total t 1 with k|k
  · rw [max_eq_left (by linarith : t-1 ≤ 0)]
    exact first q ⟨h.1,k⟩
  rw [max_eq_right (by linarith : 0 ≤ t-1)]
  have ht : Continuous (fun x : ℝ => H q (x-1)) :=
    (contH q).comp (continuous_id'.sub continuous_const)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=H q)
    (f':=fun x => H q x-H q (x-1)) k (contH q).continuousOn
    (fun _ hx => derivH q hx.1 (by linarith [hx.2,h.2]))
    (((contH q).sub ht).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((contH q).intervalIntegrable _ _) (ht.intervalIntegrable _ _)] at eq
  have shift : (∫ x in (1:ℝ)..t, H q (x-1)) = ∫ x in (0:ℝ)..(t-1),H q x := by
    simp only [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  rw [shift] at eq
  have a := intervalIntegral.integral_add_adjacent_intervals
      ((contH q).intervalIntegrable (μ:=volume) 0 1) ((contH q).intervalIntegrable _ t)
  have b := intervalIntegral.integral_add_adjacent_intervals
      ((contH q).intervalIntegrable (μ:=volume) 0 (t-1)) ((contH q).intervalIntegrable _ t)
  linarith [first q (t:=1) ⟨zero_le_one,le_rfl⟩]


theorem two_prices : H 1 1 = Real.exp 1 := firstH 1 le_rfl

theorem three_prices : H 2 2 = Real.exp 1 ^ 2 - Real.exp 1 := by
  have h : H 2 (2:ℝ) = H 1 2 := stableH 1 (by norm_num)
  rw [h,show H 1 2 = Real.exp 2 * (1 - prim (H 0) (max 0 (2 - 1))) from hstep 0 2]
  rw [show max 0 ((2:ℝ)-1) = 1 by norm_num]
  have g : prim (H 0) 1 = Real.exp (-1) := by
    unfold prim
    trans ∫ _t in (0:ℝ)..1, Real.exp (-1)
    · apply intervalIntegral.integral_congr
      intro x hx
      change Real.exp (-(x+1)) * Real.exp x = _
      rw [←Real.exp_add]
      congr 1
      ring
    simp
  rw [g]
  have h1 : Real.exp 2 * Real.exp (-1) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  rw [mul_sub, mul_one, h1, pow_two, h2]

/-- The quantity defined in Proposition A.1 of Jin and Li for L=q+1. -/
def ratio (q : ℕ) : ℝ :=
  1 + sSup {x : ℝ | ∃ θ, Good θ ∧
         (∀ y ∈ Ioc (0:ℝ) 1, ContinuousWithinAt θ (Iic y) y) ∧
         x = (∫ s in (0:ℝ)..1, θ s) - worst q θ}

theorem ratio_eq (q : ℕ) : ratio q = 1 + (H q q)⁻¹ := by
  unfold ratio
  congr 1
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · exact ⟨theta q, theta_good q, fun y _ => (contTheta q).continuousWithinAt, (lower q).symm⟩
  · rintro x ⟨g,k,_,rfl⟩
    exact upper q k

theorem three_ratio : ratio 2 = 1 + (Real.exp 1 ^ 2 - Real.exp 1)⁻¹ := by
  rw [ratio_eq]
  norm_num [three_prices]

#print axioms uniformRenewal
#print axioms ratio_eq
#print axioms three_ratio


/-- Therefore the share in the market reduction equals H/(1+H). -/
theorem share_eq (q : ℕ) : (ratio q)⁻¹ = H q q / (1 + H q q) := by
  have c : 0 < H q q := posH q (right_mem_Icc.mpr (by positivity))
  have e : 0 < 1 + (H q q)⁻¹ := by positivity
  have j : 0 < 1 + H q q := by positivity
  rw [ratio_eq]
  field_simp
  ring

theorem two_ratio : ratio 1 = 1 + (Real.exp 1)⁻¹ := by
  rw [ratio_eq,Nat.cast_one,two_prices]

#print axioms share_eq
#print axioms two_ratio

end PriceGrid
end

import GeneralApprox

/-!
# Every finite guarantee holds for arbitrary integrable rewards

The coupling estimates transfer both values, without a sign condition
on the comparison coefficient. Measurability up to completion suffices.
For signed rewards, optional selection permits clipping at zero.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace Selection.General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}

theorem online_limit (hi : Integrable X μ) (hY : ∀ m, Integrable (Y m) μ)
    (he : Tendsto (fun m => gap μ (Y m) X) atTop (𝓝 0)) (n k : ℕ) :
    Tendsto (fun m => online μ (Y m) n k) atTop (𝓝 (online μ X n k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := he.const_mul (n:ℝ)
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    rw [Real.norm_eq_abs]
    exact online_stable (hY m) hi _ _) ht

theorem prophet_limit (hi : Integrable X μ) (hY : ∀ m, Integrable (Y m) μ)
    (he : Tendsto (fun m => gap μ (Y m) X) atTop (𝓝 0)) (n k : ℕ) :
    Tendsto (fun m => prophet μ (Y m) n k) atTop (𝓝 (prophet μ X n k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := he.const_mul (n:ℝ)
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    rw [Real.norm_eq_abs]
    exact prophet_stable (hY m) hi _ _) ht

theorem valid_nonnegative {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    (hm : Measurable X) (hi : Integrable X μ) (hx : ∀ ω, 0 ≤ X ω) :
    γ * prophet μ X n k ≤ online μ X n k := by
  have he := rounded_gap hm hi hx
  have hY := rounded_int hm hi hx
  refine le_of_tendsto_of_tendsto ((prophet_limit hi hY he n k).const_mul γ)
    (online_limit hi hY he n k) (Eventually.of_forall ?_)
  intro m
  exact finite_transfer h hv μ ((label_measurable m).comp hm) (amount m) (amount_nonneg m)

theorem valid_measurable {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    (hm : Measurable X) (hi : Integrable X μ) :
    γ * prophet μ X n k ≤ online μ X n k := by
  rw [← online_pospart hi,← prophet_pospart μ X]
  exact valid_nonnegative h hv (hm.max measurable_const) hi.pos_part (fun _ => le_max_right _ _)

theorem online_congr {Z : Ω → ℝ} (hi : Integrable X μ) (he : X =ᵐ[μ] Z) (n k : ℕ) :
    online μ X n k = online μ Z n k := by
  have h := online_stable hi (hi.congr he) n k
  rw [gap_congr he,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem prophet_congr {Z : Ω → ℝ} (hi : Integrable X μ) (he : X =ᵐ[μ] Z) (n k : ℕ) :
    prophet μ X n k = prophet μ Z n k := by
  have h := prophet_stable hi (hi.congr he) n k
  rw [gap_congr he,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

/-- Transfer to any probability space, including unbounded rewards,
atoms, ties, and signed integrable random variables. -/
theorem valid_integrable {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    (hi : Integrable X μ) :
    γ * prophet μ X n k ≤ online μ X n k := by
  have hae := hi.aemeasurable
  rw [online_congr hi hae.ae_eq_mk, prophet_congr hi hae.ae_eq_mk]
  exact valid_measurable h hv hae.measurable_mk (hi.congr hae.ae_eq_mk)

theorem valid_borel {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν) :
    γ * prophet ν id n k ≤ online ν id n k :=
  valid_integrable h hv hi

end Selection.General

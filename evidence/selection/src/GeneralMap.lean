import GeneralProphet

/-!
# Exact pushforward and finite-law identities

Measurable recoding preserves the Bellman recursion and the sample
objective. For finite labels, the product measure gives exactly the
product of the original atom weights.
-/

open MeasureTheory Finset Selection.Midpoint
noncomputable section
namespace Selection.General

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure T}

theorem online_pullback {φ : Ω → T} (hφ : MeasurePreserving φ μ ν)
    {f : T → ℝ} (hf : Measurable f) (n k : ℕ) :
    online μ (f ∘ φ) n k = online ν f n k := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [online,online,ih,ih]
      exact pullback_integral hφ (f := fun x =>
        max (online ν f n (k+1)) (f x + online ν f n k))
        ((measurable_const.max (hf.add measurable_const)).aestronglyMeasurable)

theorem prophet_pullback [IsProbabilityMeasure ν] {φ : Ω → T}
    (hφ : MeasurePreserving φ μ ν) {f : T → ℝ} (hf : Measurable f) (n k : ℕ) :
    prophet μ (f ∘ φ) n k = prophet ν f n k := by
  have hπ : MeasurePreserving (fun ω : Fin n → Ω => fun i => φ (ω i)) (iid μ n) (iid ν n) :=
    measurePreserving_pi _ _ (f := fun _ => φ) (fun _ => hφ)
  exact pullback_integral hπ (sample_measurable hf n k).aestronglyMeasurable

theorem online_map (μ : Measure Ω) {φ : Ω → T} (hφ : Measurable φ)
    {f : T → ℝ} (hf : Measurable f) (n k : ℕ) :
    online μ (f ∘ φ) n k = online (μ.map φ) f n k :=
  online_pullback ⟨hφ,rfl⟩ hf n k

theorem prophet_map (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → T}
    (hφ : Measurable φ) {f : T → ℝ} (hf : Measurable f) (n k : ℕ) :
    prophet μ (f ∘ φ) n k = prophet (μ.map φ) f n k := by
  let _ := Measure.isProbabilityMeasure_map (μ := μ) hφ.aemeasurable
  exact prophet_pullback ⟨hφ,rfl⟩ hf n k

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]

def finiteLaw (μ : Measure ι) [IsProbabilityMeasure μ] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Law ι where
  weight i := μ.real {i}
  reward := f
  weight_nn _ := measureReal_nonneg
  reward_nn := hf
  total := by rw [sum_measureReal_singleton,coe_univ,measureReal_def,measure_univ,ENNReal.toReal_one]

theorem finite_online (μ : Measure ι) [IsProbabilityMeasure μ] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (n k : ℕ) :
    online μ f n k = (finiteLaw μ f hf).online n k := by
  induction n generalizing k with
  | zero => simp [online,Law.online]
  | succ n ih =>
    cases k with
    | zero => rw [online,Law.online]
    | succ k =>
      rw [online,Law.online,integral_fintype Integrable.of_finite,ih,ih]
      simp only [smul_eq_mul,finiteLaw]

theorem finite_prophet (μ : Measure ι) [IsProbabilityMeasure μ] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {n k : ℕ} (h : k ≤ n) :
    prophet μ f n k = (finiteLaw μ f hf).prophet n k := by
  let D := finiteLaw μ f hf
  have hv (ω : Fin n → ι) : sampleValue f k ω = D.bestSum k ω :=
    (best_greatest k (fun i => f (ω i))).unique (D.bestSum_greatest ω h)
  have hw (ω : Fin n → ι) : (iid μ n).real {ω} = ∏ i, D.weight (ω i) := by
    rw [measureReal_def,iid,Measure.pi_singleton,ENNReal.toReal_prod]
    rfl
  rw [prophet,integral_fintype Integrable.of_finite,Law.prophet,Law.expectation]
  apply sum_congr rfl
  intro ω _
  rw [hw,hv,smul_eq_mul]

theorem finite_transfer {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} {φ : Ω → Fin m} (hφ : Measurable φ)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    γ * prophet μ (f ∘ φ) n k ≤ online μ (f ∘ φ) n k := by
  let _ := Measure.isProbabilityMeasure_map (μ := μ) hφ.aemeasurable
  rw [online_map μ hφ (measurable_of_finite f),prophet_map μ hφ (measurable_of_finite f),
    finite_online _ f hf,finite_prophet _ f hf h]
  exact hv m _

end Selection.General

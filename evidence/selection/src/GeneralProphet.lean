import GeneralOnline

/-!
# The product-law prophet

The integrand is the maximum over all subsets of size at most k.
Its absolute value is dominated by the sum of the absolute rewards.
-/

open MeasureTheory Finset
noncomputable section
namespace Selection.General

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
variable {μ : Measure Ω} {ν : Measure T} {X Y : Ω → ℝ}

theorem pullback_integral {φ : Ω → T} (hφ : MeasurePreserving φ μ ν)
    {f : T → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫ ω, f (φ ω) ∂μ) = ∫ t, f t ∂ν := by
  rw [← hφ.map_eq] at hf ⊢
  exact (integral_map hφ.aemeasurable hf).symm

abbrev iid (μ : Measure Ω) (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ : Fin n => μ)

def sampleValue (X : Ω → ℝ) (k : ℕ) {n : ℕ} (ω : Fin n → Ω) :=
  best k (fun i => X (ω i))

def prophet (μ : Measure Ω) (X : Ω → ℝ) (n k : ℕ) :=
  ∫ ω, sampleValue X k ω ∂iid μ n

theorem prophet_pospart (μ : Measure Ω) (X : Ω → ℝ) (n k : ℕ) :
    prophet μ (fun ω => max (X ω) 0) n k = prophet μ X n k := by
  unfold prophet sampleValue
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => best_pospart k (fun i => X (ω i)))

theorem prophet_nonneg (μ : Measure Ω) (X : Ω → ℝ) (n k : ℕ) :
    0 ≤ prophet μ X n k :=
  integral_nonneg (fun _ => best_nonneg _ _)

theorem sample_measurable (hX : Measurable X) (n k : ℕ) :
    Measurable (sampleValue X k (n := n)) :=
  (best_cont n k).measurable.comp (measurable_pi_iff.mpr
    (fun i => hX.comp (measurable_pi_apply i)))

variable [IsProbabilityMeasure μ]

theorem coordinate_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → Ω => ω i) (iid μ n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

theorem coordinate_int (hX : Integrable X μ) {n : ℕ} (i : Fin n) :
    Integrable (fun ω : Fin n → Ω => X (ω i)) (iid μ n) :=
  ((coordinate_preserving μ i).integrable_comp hX.aestronglyMeasurable).mpr hX

theorem sample_int (hX : Integrable X μ) (n k : ℕ) :
    Integrable (sampleValue X k (n := n)) (iid μ n) := by
  have hsum : Integrable (fun ω : Fin n → Ω => ∑ i, |X (ω i)|) (iid μ n) :=
    integrable_finsetSum _ (fun i _ => (coordinate_int hX i).abs)
  have hmeas : AEMeasurable (fun ω : Fin n → Ω => fun i => X (ω i)) (iid μ n) :=
    aemeasurable_pi_iff.mpr (fun i => (coordinate_int hX i).aemeasurable)
  refine hsum.mono' (((best_cont n k).measurable.comp_aemeasurable hmeas).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro ω
  change ‖best k (fun i => X (ω i))‖ ≤ _
  rw [Real.norm_of_nonneg (best_nonneg _ _)]
  exact best_le k _

theorem prophet_difference (hX : Integrable X μ) (hY : Integrable Y μ) (n k : ℕ) :
    prophet μ X n k - prophet μ Y n k ≤ n * gap μ X Y := by
  let f := fun i : Fin n => fun ω : Fin n → Ω => |X (ω i)-Y (ω i)|
  have hi (i : Fin n) : Integrable (f i) (iid μ n) := coordinate_int (gap_int hX hY) i
  have he (i : Fin n) : (∫ ω, f i ω ∂iid μ n) = gap μ X Y :=
    pullback_integral (coordinate_preserving μ i) (gap_int hX hY).aestronglyMeasurable
  unfold prophet
  rw [← integral_sub (sample_int hX _ _) (sample_int hY _ _)]
  calc
    _ ≤ ∫ ω, ∑ i, f i ω ∂iid μ n :=
      integral_mono ((sample_int hX n k).sub (sample_int hY n k))
        (integrable_finsetSum _ (fun i _ => hi i))
        (fun ω => best_sub k (fun i => X (ω i)) (fun i => Y (ω i)))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp only [he, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem prophet_stable (hX : Integrable X μ) (hY : Integrable Y μ) (n k : ℕ) :
    |prophet μ X n k - prophet μ Y n k| ≤ n * gap μ X Y := by
  rw [abs_sub_le_iff]
  exact ⟨prophet_difference hX hY _ _,by rw [gap_symm]; exact prophet_difference hY hX _ _⟩

end Selection.General

import GeneralTransfer

/-!
# Embedding the finite instances as real Borel laws

First put the weights on a finite measurable space, then map each
label to its reward. Equal rewards merge and zero-weight labels are
harmless. Both objective values are preserved exactly.
-/

open MeasureTheory Finset Selection.Midpoint
noncomputable section
namespace Selection.General

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def atoms (D : Law ι) : Measure ι :=
  Measure.sum (fun i => ENNReal.ofReal (D.weight i) • Measure.dirac i)

instance atoms_prob (D : Law ι) : IsProbabilityMeasure (atoms D) where
  measure_univ := by
    rw [atoms,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => D.weight_nn i),D.total,ENNReal.ofReal_one]

theorem atoms_weight (D : Law ι) (i : ι) : (atoms D).real {i} = D.weight i := by
  classical
  rw [measureReal_def,atoms,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype]
  have he (j : ι) : (ENNReal.ofReal (D.weight j) • Measure.dirac j) {i} =
      if j=i then ENNReal.ofReal (D.weight j) else 0 := by
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
    by_cases h : j=i
    · simp [h]
    · simp [h]
  simp only [he,sum_ite_eq',mem_univ,if_true,ENNReal.toReal_ofReal (D.weight_nn i)]

theorem finite_atoms (D : Law ι) :
    finiteLaw (atoms D) D.reward D.reward_nn = D := by
  have hw : (fun i => (atoms D).real {i}) = D.weight := funext (atoms_weight D)
  unfold finiteLaw
  congr

def realLaw (D : Law ι) : Measure ℝ :=
  (atoms D).map D.reward

instance realLaw_prob (D : Law ι) : IsProbabilityMeasure (realLaw D) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite D.reward).aemeasurable

theorem realLaw_integrable (D : Law ι) : Integrable id (realLaw D) := by
  rw [realLaw,integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_of_finite D.reward).aemeasurable]
  exact Integrable.of_finite

theorem realLaw_nonnegative (D : Law ι) : ∀ᵐ x ∂realLaw D, 0 ≤ x := by
  unfold realLaw
  rw [ae_map_iff (measurable_of_finite D.reward).aemeasurable measurableSet_Ici]
  exact Filter.Eventually.of_forall D.reward_nn

theorem embed_online (D : Law ι) (n k : ℕ) : online (realLaw D) id n k = D.online n k := by
  rw [realLaw,← online_map (atoms D) (measurable_of_finite D.reward) measurable_id,
      Function.id_comp,finite_online (atoms D) D.reward D.reward_nn,finite_atoms]

theorem embed_prophet (D : Law ι) {n k : ℕ} (h : k ≤ n) :
    prophet (realLaw D) id n k = D.prophet n k := by
  rw [realLaw,← prophet_map (atoms D) (measurable_of_finite D.reward) measurable_id,
      Function.id_comp,finite_prophet (atoms D) D.reward D.reward_nn h,finite_atoms]

/-- Nonnegative real-valued laws as in the paper. -/
def BorelValid (n k : ℕ) (γ : ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable id ν → (∀ᵐ x ∂ν, 0 ≤ x) →
    γ * prophet ν id n k ≤ online ν id n k

/-- Optional selection also extends the guarantee to signed rewards. -/
def SignedValid (n k : ℕ) (γ : ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable id ν →
    γ * prophet ν id n k ≤ online ν id n k

theorem valid_iff_borel {n k : ℕ} (h : k ≤ n) (γ : ℝ) :
    Clock.Valid n k γ ↔ BorelValid n k γ := by
  constructor
  · intro hv ν hν hi _
    exact valid_borel h hv ν hi
  · intro hv m D
    have hg := hv (realLaw D) (realLaw_prob D) (realLaw_integrable D) (realLaw_nonnegative D)
    rw [embed_online,embed_prophet D h] at hg
    exact hg

theorem valid_iff_signed {n k : ℕ} (h : k ≤ n) (γ : ℝ) :
    Clock.Valid n k γ ↔ SignedValid n k γ := by
  constructor
  · intro hv ν hν hi
    exact valid_borel h hv ν hi
  · intro hv
    exact (valid_iff_borel h γ).mpr (fun ν hν hi _ => hv ν hν hi)

end Selection.General

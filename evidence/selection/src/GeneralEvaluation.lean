import GeneralPolicy

/-!
# Product-space evaluation of the history-dependent decisions

The split into the current offer and the remaining sample is a
measure-preserving equivalence. Fubini therefore gives the exact
conditional recursion on each branch, including at zero or one
acceptance probability.
-/

open MeasureTheory Filter Finset
noncomputable section
namespace Selection.General.Policy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {n k t : ℕ}

def expected (P : Policy Ω n k t) (μ : Measure Ω) (X : Ω → ℝ) (h : Fin t → Ω) :=
  ∫ w, P.gain X h w ∂iid μ n

theorem gain_int (P : Policy Ω n k t) (hi : Integrable X μ) (h : Fin t → Ω) :
    Integrable (P.gain X h) (iid μ n) := by
  let Y := hi.aemeasurable.mk X
  have he : ∀ᵐ w ∂iid μ n, ∀ i, X (w i) = Y (w i) := by
    apply ae_all_iff.mpr
    intro i
    have hp := coordinate_preserving μ i
    have hy : X =ᵐ[Measure.map (fun w : Fin n → Ω => w i) (iid μ n)] Y := by
      rw [hp.map_eq]
      exact hi.aemeasurable.ae_eq_mk
    exact ae_of_ae_map hp.aemeasurable hy
  have hm : AEStronglyMeasurable (P.gain X h) (iid μ n) :=
    (P.gain_measurable hi.aemeasurable.measurable_mk h).aestronglyMeasurable.congr
      (he.mono (fun w hw => (P.gain_congr h (w := w) hw).symm))
  have hs : Integrable (fun w : Fin n → Ω => ∑ i, |X (w i)|) (iid μ n) :=
    integrable_finsetSum _ (fun i _ => (coordinate_int hi i).abs)
  exact hs.mono' hm (Eventually.of_forall (fun w => by rw [Real.norm_eq_abs]; exact P.gain_bound X h w))

/-- The continuation values after each realized first label. -/
def mix (q : (Fin t → Ω) × Ω → ℝ)
    (skip : Policy Ω n (k+1) (t+1)) (take : Policy Ω n k (t+1))
    (μ : Measure Ω) (X : Ω → ℝ) (h : Fin t → Ω) (x : Ω) :=
  (1-q (h,x)) * skip.expected μ X (extend h x) +
    q (h,x) * (X x + take.expected μ X (extend h x))

theorem expected_step (hi : Integrable X μ) (q : (Fin t → Ω) × Ω → ℝ)
    (hmeas : Measurable q) (hp : ∀ w, q w ∈ Set.Icc (0:ℝ) 1)
    (skip : Policy Ω n (k+1) (t+1)) (take : Policy Ω n k (t+1))
    (h : Fin t → Ω) :
    Integrable (mix q skip take μ X h) μ ∧
      (decide q hmeas hp skip take).expected μ X h =
        ∫ x, mix q skip take μ X h x ∂μ := by
  let P := decide q hmeas hp skip take
  let g := fun z : Ω × (Fin n → Ω) => P.gain X h ((peel n).symm z)
  have he := MeasurePreserving.symm (peel n) (peel_preserving μ n)
  have hP := P.gain_int hi h
  have hg : Integrable g (μ.prod (iid μ n)) := (he.integrable_comp hP.aestronglyMeasurable).mpr hP
  have hf : (fun x => ∫ w, g (x,w) ∂iid μ n) = mix q skip take μ X h := by
    funext x
    have hs := skip.gain_int hi (extend h x)
    have ht := take.gain_int hi (extend h x)
    have hu : Integrable (fun w => X x + take.gain X (extend h x) w) (iid μ n) :=
      (integrable_const _).add ht
    have hv : Integrable (fun w => (1-q (h,x))*skip.gain X (extend h x) w) (iid μ n) :=
      hs.const_mul _
    have ha : Integrable (fun w => q (h,x)*(X x + take.gain X (extend h x) w)) (iid μ n) :=
      hu.const_mul _
    simp only [g,P,gain,MeasurableEquiv.apply_symm_apply]
    rw [integral_add hv ha, integral_const_mul, integral_const_mul (q (h,x)),
      integral_add (integrable_const _) ht,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rfl
  rw [← hf]
  refine ⟨hg.integral_prod_left,?_⟩
  change P.expected μ X h = _
  rw [expected,← integral_prod g hg]
  exact (he.integral_comp' (P.gain X h)).symm

end Selection.General.Policy

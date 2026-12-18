import AllHorizons
import GeneralCheck
import CountCheck
import CountAsymptotic

/-!
# Every horizon, with the policy class and both objective values explicit

The online benchmark below is a supremum over feasible measurable
history-dependent decisions on the actual product law. The offline
benchmark integrates the best subset on the same sample space.
-/

noncomputable section
open MeasureTheory Filter Topology Finset Selection.General
namespace Selection.Horizons

/-- A fresh draw is seen before its irrevocable acceptance decision.
The attainable values integrate gains over n independent observations. -/
def adaptive (ν : Measure ℝ) (n k : ℕ) : ℝ :=
  sSup (attainable ν id n k)

/-- All laws are included regardless of boundedness or atoms. -/
def adaptiveRatios (k n : ℕ) : Set ℝ :=
  {z | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Integrable id ν ∧
         (∀ᵐ x ∂ν, 0 ≤ x) ∧ 0 < (∫ x, x ∂ν) ∧
            z = adaptive ν n k / (∫ sample, best k sample ∂iid ν n)}

def adaptiveRatio (k n : ℕ) := sInf (adaptiveRatios k n)

variable {k n : ℕ}

theorem objectives (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (n k : ℕ) :
    IsGreatest (attainable ν id n k) (adaptive ν n k) ∧
    adaptive ν n k = online ν id n k ∧
    (∀ x : Fin n → ℝ, IsGreatest
      {v | ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, x i) = v}
      (best k x)) ∧
    (∫ sample, best k sample ∂iid ν n) = prophet ν id n k := by
  have hg := online_greatest hi n k
  have eq : adaptive ν n k = online ν id n k := hg.csSup_eq
  rw [eq]
  exact ⟨hg,rfl,best_greatest k,rfl⟩

theorem ratio_eq (k n : ℕ) : adaptiveRatio k n = guarantee k n := by
  have same : adaptiveRatios k n = borelRatios k n := by
    ext z
    constructor
    · rintro ⟨ν,hν,hi,hx,hp,rfl⟩
      exact ⟨ν,hν,hi,hx,hp,congrArg (fun v => v / prophet ν id n k) (objectives ν hi n k).2.1⟩
    · rintro ⟨ν,hν,hi,hx,hp,rfl⟩
      exact ⟨ν,hν,hi,hx,hp,congrArg (fun v => v / prophet ν id n k) (objectives ν hi n k).2.1.symm⟩
  rw [adaptiveRatio,guarantee,same]

theorem legal_denominator (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (pos : 0 < ∫ x, x ∂ν) (hk : 0 < k) (hn : 0 < n) :
    0 < (∫ sample, best k sample ∂iid ν n) :=
  prophet_pos ν hi hn hk pos

theorem nonempty (k n : ℕ) : (adaptiveRatios k n).Nonempty := by
  let D := certain
  have hi := realLaw_integrable D
  have hp : 0 < D.prophet 1 1 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<↑(1:ℕ)) (certain_prophet le_rfl)
  have hm := positive_mean _ hi (realLaw_nonnegative D)
    (show 0 < prophet (realLaw D) id 1 1 by rwa [embed_prophet D le_rfl])
  exact ⟨_,realLaw D,realLaw_prob D,hi,realLaw_nonnegative D,hm,rfl⟩

/-- Jiang, Ma and Zhang's horizon comparison, with a strict quantitative
finite bound. The input is just the positivity of the capacity. -/
theorem adaptive_horizons (hk : 0 < k) :
    Tendsto (adaptiveRatio k) atTop (𝓝 (sInf (adaptiveRatio k '' Set.Ioi 0))) ∧
    sInf (adaptiveRatio k '' Set.Ici k) = sInf (adaptiveRatio k '' Set.Ioi 0) ∧
    (∀ n, 0 < n → sInf (adaptiveRatio k '' Set.Ioi 0) < adaptiveRatio k n) ∧
    (∀ n, k ≤ n →
      sInf (adaptiveRatio k '' Set.Ioi 0) + 0.004*√k/n ≤ adaptiveRatio k n) := by
  rw [show adaptiveRatio k = guarantee k from funext (ratio_eq k)]
  exact all_horizons hk

/-- The absolute guarantee before the infimum, for every i.i.d. offer law. -/
theorem policy_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hk : 0 < k) (hn : k ≤ n) :
    (sInf (adaptiveRatio k '' Set.Ioi 0) + 0.004*√k/n) *
      (∫ sample, best k sample ∂iid ν n) ≤ adaptive ν n k := by
  rw [show adaptiveRatio k = guarantee k from funext (ratio_eq k), (objectives ν hi n k).2.1]
  have eq : guarantee k '' Set.Ioi 0 = gamma k '' Set.Ioi 0 :=
    Set.EqOn.image_eq (fun _ h => same_guarantee hk h)
  rw [eq,(every_capacity hk).2.2.2.2]
  exact all_rewards hi hk hn

/-- All ratios entering the worst-law infimum are nonnegative. -/
theorem bounded (hk : 0 < k) (hn : 0 < n) : BddBelow (adaptiveRatios k n) := by
  refine ⟨0,?_⟩
  rintro z ⟨ν,hν,hi,hx,hp,rfl⟩
  rw [(objectives ν hi n k).2.1]
  exact div_nonneg (online_nonneg ν id n k) (legal_denominator ν hi hp hk hn).le

/-- A deterministic measurable decision rule attains the lower bound. -/
theorem attained (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hk : 0 < k) (hn : k ≤ n) :
    ∃ P : Policy ℝ n k 0, P.deterministic ∧
      P.expected ν id Fin.elim0 = adaptive ν n k ∧
      (sInf (adaptiveRatio k '' Set.Ioi 0) + 0.004*√k/n) *
        (∫ sample, best k sample ∂iid ν n) ≤ P.expected ν id Fin.elim0 := by
  have eq := (Policy.bellman_attains hi n k Fin.elim0).trans (objectives ν hi n k).2.1.symm
  exact ⟨Policy.bellmanRule hi n k 0,Policy.bellman_deterministic hi n k 0,
    eq,(policy_bound ν hi hk hn).trans_eq eq.symm⟩

#print axioms bounded
#print axioms attained
#print axioms SelectionCounts.low_strictAnti
#print axioms SelectionCounts.sharp_limit
#print axioms objectives
#print axioms legal_denominator
#print axioms nonempty
#print axioms adaptive_horizons
#print axioms policy_bound

end Selection.Horizons

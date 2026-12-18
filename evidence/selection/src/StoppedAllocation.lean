import StoppedTilt
import StoppedCost

/-!
# A finite beta allocation implies the stopped-process inequality

An occupancy measure at (j+1,r+1) records each visit to that open
state with its chosen probability q. The sum over open states has the
prescribed beta distribution. Flow conservation is written in its
finite test-function form, with no terminal mass needed explicitly.
-/

open Real Finset MeasureTheory Filter Topology
noncomputable section
namespace SelectionStop

def gather (k n : ℕ) (μ : ℕ → ℕ → Measure ℝ) (f : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ j ∈ range k, ∑ r ∈ range n, ∫ q in Set.Icc (0:ℝ) 1, f j r q ∂μ j r

/-- The finite probability-assignment hypothesis. The measure indices
j,r correspond to j+1 available slots and r+1 remaining trials.
The scalar γ is the expected number of trials divided by n. -/
structure Allocation (n k : ℕ) (γ : ℝ) where
  visits : ℕ → ℕ → Measure ℝ
  finite : ∀ j r, IsFiniteMeasure (visits j r)
  balance : ∀ V : ℕ → ℕ → ℝ, (∀ r, V 0 r = 0) → (∀ j, V j 0 = 0) →
    gather k n visits (drift V) = V k n
  aggregate : ∀ f : ℝ → ℝ, Continuous f →
    gather k n visits (fun _ _ => f) = (n*γ) * betaAvg k (n-k) f

namespace Allocation

variable {n k : ℕ} {γ : ℝ} (P : Allocation n k γ)
include P

theorem nonneg (hn : 0 < n) : 0 ≤ γ := by
  have hh := P.aggregate (fun _ => 1) continuous_const
  rw [beta_const,mul_one] at hh
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < n)
  rw [← hh]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
    integral_nonneg (fun _ => zero_le_one)))

theorem drift_test (hk : 0 < k) (h : k < n) (a : ℝ) :
    value (share k n) a k n ≤ γ * (1/2-2*a*k) := by
  have hn : 0 < n := by omega
  have hp := share_pos hk hn
  have hp' := share_lt h
  calc
    _ = gather k n P.visits (drift (value (share k n) a)) :=
      (P.balance _ (value_zero_slots _ _) (value_zero_time _ _)).symm
    _ ≤ gather k n P.visits (fun _ _ => test (share k n) a) := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro r _
      let _ := P.finite j r
      have hc : Continuous (drift (value (share k n) a) j r) := by
        unfold drift
        fun_prop
      exact setIntegral_mono_on hc.integrableOn_Icc (test_cont _ _).integrableOn_Icc
        measurableSet_Icc (fun _ hq => drift_bound hp hp' a j r hq)
    _ = γ * (n * betaAvg k (n-k) (test (share k n) a)) := by
      rw [P.aggregate _ (test_cont _ _),mul_comm (n:ℝ),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (beta_test hk h a) (P.nonneg hn)

/-- Exact finite test at every tilt. It depends on flow and allocation,
not on any presumed entropy bound or limiting experiment. -/
theorem finite_test (hk : 0 < k) (h : k < n) (a : ℝ) :
    -1/2 - log (reference (share k n) a k n) ≤
      (2*a*k-1/2)*(1-γ) := by
  have ht := P.drift_test hk h a
  rw [value,share_mul (by omega : 0 < n)] at ht
  linarith only [ht]

theorem finite_tilt (hk : 0 < k) (h : k < n) :
    -1/2 - log (reference (share k n) (tilt k) k n) ≤
      (5.4-mesh k/2)*(√k*(1-γ)) := by
  have he := P.finite_test hk h (tilt k)
  have hm : 2*tilt k*k-1/2 = (5.4-mesh k/2)*√k := by
    rw [tilt]
    linarith only [mesh_times hk,mesh_root hk]
  rw [hm,mul_assoc] at he
  exact he

end Allocation

/-- A convergent sequence of attainable finite allocations is enough
to pass to the displayed comparison in the paper. -/
theorem stopped_of_allocations {k : ℕ} (hk : 0 < k) {β : ℝ} {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 β))
    (hA : ∀ᶠ n in atTop, Nonempty (Allocation n k (γ n))) :
    stopped k β := by
  have hl := ((reference_limit hk).log (M_pos hk (tilt k)).ne').const_sub (-1/2)
  have hr := ((hγ.const_sub 1).const_mul (√(k:ℝ))).const_mul (5.4-mesh k/2)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hA,eventually_ge_atTop (k+1)] with n hn hu
  obtain ⟨P⟩ := hn
  exact P.finite_tilt hk (by omega)

/-- The application to the comparison theorem. Only the assignment
and limit are supplied by the selection model. -/
theorem cost_of_allocations {k : ℕ} (hk : 0 < k) {β : ℝ} {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 β))
    (hA : ∀ᶠ n in atTop, Nonempty (Allocation n k (γ n))) :
    0.153+0.060/√k < √k*(1-β) :=
  competition_cost hk (stopped_of_allocations hk hγ hA)

end SelectionStop

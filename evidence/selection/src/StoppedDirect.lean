import StoppedWitness
import StoppedCheck

/-!
# The stopped comparison directly from finite i.i.d. reward laws

For the stated upper bound, testing a single constructed family of
equiprobable laws suffices. No common online policy, allocation or
separation result is assumed.
-/

open Real Filter Topology Selection.Midpoint
noncomputable section
namespace SelectionStop

/-- The particular family of finite instances used in the proof. -/
def witness {n k : ℕ} (hk : 0 < k) (hn : k < n) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} (hm : 0 < m) : Law (Fin m) :=
  (stoppedPotential (share_pos hk (by omega : 0 < n)) (share_lt hn).le ha).law k n hm

/-- Testing only equiprobable finite instances is sufficient. -/
def UniformGuarantee (n k : ℕ) (γ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ D : Law (Fin m), (∀ i, D.weight i = 1/(m:ℝ)) →
    γ * D.prophet n k ≤ D.online n k

theorem witness_test {n k : ℕ} (hk : 0 < k) (hn : k < n) {a γ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 ≤ γ)
    (hw : ∀ m : ℕ, ∀ hm : 0 < m,
      γ * (witness hk hn ha hm).prophet n k ≤ (witness hk hn ha hm).online n k) :
    -1/2 - log (reference (share k n) a k n) ≤ (2*a*k-1/2)*(1-γ) := by
  let D := stoppedPotential (share_pos hk (by omega : 0 < n)) (share_lt hn).le ha
  let f := fun y => -test (share k n) a y
  have hc : Continuous f := (test_cont _ _).neg
  have hl : γ * (n * betaAvg k (n-k) f) ≤ D.V k n := by
    apply le_of_tendsto (((tapered_avg_limit k (n-k) hc).const_mul (n:ℝ)).const_mul γ)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (mul_le_mul_of_nonneg_left (witness_prophet hk hn ha hm) hγ).trans
      ((hw m hm).trans (D.online_bound hm le_rfl le_rfl))
  have hneg : betaAvg k (n-k) f = -betaAvg k (n-k) (test (share k n) a) := by
    simp only [betaAvg,f,neg_mul,intervalIntegral.integral_neg]
  rw [hneg] at hl
  have he := mul_le_mul_of_nonneg_left (beta_test hk hn a) hγ
  change _ ≤ -value (share k n) a k n at hl
  rw [value,share_mul (by omega : 0 < n)] at hl
  linarith only [he,hl]

theorem witness_tilt {n k : ℕ} (hk : 0 < k) (hn : k < n) {γ : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 ≤ tilt k)
    (hw : ∀ m : ℕ, ∀ hm : 0 < m,
      γ * (witness hk hn ha hm).prophet n k ≤ (witness hk hn ha hm).online n k) :
    -1/2 - log (reference (share k n) (tilt k) k n) ≤
      (5.4-mesh k/2)*(√k*(1-γ)) := by
  have he := witness_test hk hn ha hγ hw
  have hm : 2*tilt k*k-1/2 = (5.4-mesh k/2)*√k := by
    rw [tilt]
    linarith only [mesh_times hk,mesh_root hk]
  rw [hm,mul_assoc] at he
  exact he

/-- Under the finite-law guarantee, the displayed stopped-process
inequality follows by the exact count and arrival limits. -/
theorem stopped_of_uniform {k : ℕ} (hk : 0 < k) {β : ℝ} {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 β))
    (hA : ∀ᶠ n in atTop, 0 ≤ γ n ∧ UniformGuarantee n k (γ n)) :
    stopped k β := by
  have hl := ((reference_limit hk).log (M_pos hk (tilt k)).ne').const_sub (-1/2)
  have hr := ((hγ.const_sub 1).const_mul (√(k:ℝ))).const_mul (5.4-mesh k/2)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hA,eventually_ge_atTop (k+1)] with n hn hu
  have ha : 0 ≤ tilt k := by unfold tilt; have := mesh_pos hk; positivity
  apply witness_tilt hk (by omega) hn.1 ha
  intro m hm
  exact hn.2 m hm _ (fun _ => rfl)

/-- Equation (7) for any limit of valid worst-case finite guarantees. -/
theorem cost_of_uniform {k : ℕ} (hk : 0 < k) {β : ℝ} {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 β))
    (hA : ∀ᶠ n in atTop, 0 ≤ γ n ∧ UniformGuarantee n k (γ n)) :
    0.153+0.060/√k < √k*(1-β) :=
  competition_cost hk (stopped_of_uniform hk hγ hA)

end SelectionStop

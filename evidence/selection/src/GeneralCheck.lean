import GeneralOptimal

/-!
# General integrable i.i.d. rewards

The main result exposes the two optimizations and the guarantee on
the product-space sample payoff. The law may have atoms, unbounded
support and signed values. Selection is optional, up to k offers.
-/

open MeasureTheory
noncomputable section
namespace Selection.General

/-- A finite-law guarantee is realized by a deterministic measurable
policy. It is optimal even among all the randomized history-dependent
policies above. No common-policy or continuity assumption is required. -/
theorem general_guarantee {n k : ℕ} (h : k ≤ n) {γ : ℝ} (hv : Clock.Valid n k γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hi : Integrable X μ) :
    IsGreatest (attainable μ X n k) (online μ X n k) ∧
    (∀ w : Fin n → Ω, IsGreatest
      {v | ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, X (w i)) = v}
      (sampleValue X k w)) ∧
    ∃ P : Policy Ω n k 0, P.deterministic ∧
      P.expected μ X Fin.elim0 = online μ X n k ∧
      γ * (∫ w : Fin n → Ω, best k (fun i => X (w i))
        ∂Measure.pi (fun _ : Fin n => μ)) ≤ P.expected μ X Fin.elim0 := by
  refine ⟨online_greatest hi n k,fun w => best_greatest k (fun i => X (w i)),
    Policy.bellmanRule hi n k 0,Policy.bellman_deterministic hi n k 0,
    Policy.bellman_attains hi n k Fin.elim0,?_⟩
  rw [Policy.bellman_attains]
  exact valid_integrable h hv hi

#print axioms best_greatest
#print axioms sample_int
#print axioms online_stable
#print axioms prophet_stable
#print axioms finite_prophet
#print axioms rounded_gap
#print axioms valid_integrable
#print axioms valid_borel
#print axioms embed_online
#print axioms embed_prophet
#print axioms valid_iff_borel
#print axioms valid_iff_signed
#print axioms Policy.joint_measurable
#print axioms Policy.gain_int
#print axioms Policy.expected_step
#print axioms Policy.dominated
#print axioms Policy.bellman_deterministic
#print axioms Policy.bellman_attains
#print axioms online_greatest
#print axioms general_guarantee

end Selection.General

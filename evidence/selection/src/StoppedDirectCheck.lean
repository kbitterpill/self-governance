import StoppedDirect

/-!
# A hard finite instance for every sufficiently long horizon

The margin ε may depend on capacity but is uniform in the horizon.
No convergence, assignment or probability-law assumption is needed.
The prophet is a maximum over subsets of the finite i.i.d. sample.
-/

open Real Filter Topology Selection.Midpoint
noncomputable section
namespace SelectionStop

theorem hard_instances {k : ℕ} (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, 0 < m ∧ ∃ D : Law (Fin m), (∀ i, D.weight i = 1/(m:ℝ)) ∧
        D.online n k < (1-(0.153+0.060/√k+ε)/√k)*D.prophet n k := by
  let d := 5.4-mesh k/2
  let b := 0.153+0.060*mesh k
  let L := -1/2 - log (M k (tilt k))
  have hd : 0 < d := by unfold d; linarith only [mesh_le_one hk]
  have hgap : 0 < L-d*b := sub_pos.mpr (analytic_log hk)
  let ε := min 0.1 ((L-d*b)/(2*d))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have he : d*(b+ε) < L := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*d)).mp (min_le_right 0.1 ((L-d*b)/(2*d)))
    unfold ε
    linarith only [h,hgap]
  let γ := 1-(b+ε)/√k
  have hg : 0 ≤ γ := by
    have hz := mesh_le_one hk
    have hl : 1 ≤ √(k:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by simpa using (show (1:ℝ) ≤ k by exact_mod_cast hk))
    apply sub_nonneg.mpr
    rw [div_le_one (by positivity)]
    have hu : ε ≤ 0.1 := min_le_left _ _
    unfold b
    linarith
  have hg' : √k*(1-γ) = b+ε := by unfold γ; rw [sub_sub_cancel]; field_simp
  have hl := ((reference_limit hk).log (M_pos hk (tilt k)).ne').const_sub (-1/2)
  have ha : 0 ≤ tilt k := by unfold tilt; have := mesh_pos hk; positivity
  refine ⟨ε,hε,?_⟩
  filter_upwards [hl.eventually_const_lt he,eventually_ge_atTop (k+1)] with n hn hnk
  have hu : k < n := by omega
  have hw : ∃ m : ℕ, ∃ hm : 0 < m,
      (witness hk hu ha hm).online n k < γ * (witness hk hu ha hm).prophet n k := by
    by_contra! hall
    have ht := witness_tilt hk hu hg ha hall
    rw [hg'] at ht
    exact (not_lt_of_ge ht) hn
  obtain ⟨m,hm,hw'⟩ := hw
  refine ⟨m,hm,witness hk hu ha hm,fun _ => rfl,?_⟩
  rw [div_eq_mul_one_div (0.060:ℝ)]
  exact hw'

#print axioms growth_step
#print axioms Potential.reward_anti
#print axioms Potential.bellman_sum
#print axioms Potential.online_bound
#print axioms prophet_beta
#print axioms witness_prophet
#print axioms witness_test
#print axioms stopped_of_uniform
#print axioms cost_of_uniform
#print axioms hard_instances
#print axioms Selection.Midpoint.Law.online_greatest
#print axioms Selection.Midpoint.Law.bestSum_greatest

end SelectionStop

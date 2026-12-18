import CountBridge
import Spare

/-!
# Every finite adaptive i.i.d. selection horizon beats the limit

The declarations below join the finite-law comparisons. In particular
the input to the main statement is just a positive integer capacity.
The finite infimum uses arbitrary nonnegative real rewards with arbitrary
probability weights and a positive expected prophet value. The index
n counts independent observations from the same law.
-/
noncomputable section
open Filter Topology Finset Selection.Midpoint Selection.Clock
namespace Selection.Horizons

variable {k n : ℕ}

theorem uniform_gap (hk : 0 < k) (hn : k ≤ n) :
    beta k + 0.004*√k/n ≤ gamma k n :=
  compare hk hn (fun h => SelectionCounts.clock_count_margin hk h (beta_nonneg hk) (cost hk))

theorem by_law {m : ℕ} (D : Law (Fin m)) (hk : 0 < k) (hn : k ≤ n) :
    (beta k + 0.004*√k/n) * D.prophet n k ≤ D.online n k :=
  (mul_le_mul_of_nonneg_right (uniform_gap hk hn) (full_nonneg D hn)).trans (valid hk hn m D)

/-- Both optimization meanings and the integrated inequality, for any input law. -/
theorem adaptive_benchmark {m : ℕ} (D : Law (Fin m)) (hk : 0 < k) (hn : k ≤ n) :
    IsGreatest {v | D.attainable n k v} (D.online n k) ∧
    (∀ sample : Fin n → Fin m, IsGreatest
      {v | ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, D.reward (sample i)) = v}
      (D.bestSum k sample)) ∧
    (beta k + 0.004*√k/n) * (∑ sample : Fin n → Fin m,
      (∏ i, D.weight (sample i)) * D.bestSum k sample) ≤ D.online n k :=
  ⟨D.online_greatest n k, fun sample => D.bestSum_greatest sample hn, by_law D hk hn⟩

theorem every_capacity (hk : 0 < k) :
    (∀ n, k ≤ n → beta k + 0.004*√k/n ≤ gamma k n) ∧
    (∀ n, 0 < n → beta k < gamma k n) ∧
    Tendsto (gamma k) atTop (𝓝 (beta k)) ∧
    sInf (gamma k '' Set.Ici k) = beta k ∧
    sInf (gamma k '' Set.Ioi 0) = beta k := by
  have all : ∀ n, k ≤ n → compared k n := fun _ hn => uniform_gap hk hn
  refine ⟨all,?_,convergence hk all,infimum_eq hk all,infimum_all hk all⟩
  intro n hn
  rcases le_total n k with lo|hi
  · exact strict_spare hk hn lo
  · exact positive_gap hk hi (all n hi)

/-- The horizon question stated without an auxiliary asymptotic quantity. -/
theorem limit_is_infimum (hk : 0 < k) :
    Tendsto (gamma k) atTop (𝓝 (sInf (gamma k '' Set.Ioi 0))) ∧
    (∀ n, 0 < n → sInf (gamma k '' Set.Ioi 0) < gamma k n) ∧
    (∀ n, k ≤ n → sInf (gamma k '' Set.Ioi 0) + 0.004*√k/n ≤ gamma k n) := by
  obtain ⟨bound,strict,conv,_,infimum⟩ := every_capacity hk
  rw [infimum]
  exact ⟨conv,strict,bound⟩

#print axioms adaptive_benchmark
#print axioms every_capacity
#print axioms limit_is_infimum
end Selection.Horizons

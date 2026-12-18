import StoppedApprox
import BinomialCash
import UrnBeta

/-!
# Connection to finite independent samples

The only imports from the other packages are their finite-law benchmark
calculation and normalized beta formula. The two beta normalizations
are proved equal here.
-/

open Real Finset intervalIntegral Selection.Midpoint
noncomputable section
namespace SelectionStop

theorem same_density {k n : ℕ} (hk : 0 < k) (hn : k < n) :
    betaDensity k (n-k) = SelectionUrn.Beta.density n k := by
  have h0 : k-1 ≤ n-2 := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial h0
  rw [show n-2-(k-1)=n-k-1 by omega] at hc
  have he := Nat.factorial_succ (n-2)
  rw [show n-2+1=n-1 by omega,← hc] at he
  have he' : ((n-1).factorial:ℝ) =
      ((n:ℝ)-1)*((n-2).choose (k-1) * ((k-1).factorial:ℝ) * (n-k-1).factorial) := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n)]
    exact_mod_cast he
  have h1 := Nat.factorial_pos (k-1)
  have h2 := Nat.factorial_pos (n-k-1)
  have h3 := Nat.factorial_pos (n-1)
  funext y
  rw [SelectionUrn.Beta.density_formula hk hn,betaDensity,kernel,normB,
    show k-1+(n-k-1)+1=n-1 by omega]
  field_simp
  rw [he']
  ring

variable {ι : Type*} [Fintype ι]

def partialReward (D : Law ι) (q : ℝ) := D.layers.layerSum (fun p => min q p)

theorem partial_cont (D : Law ι) : Continuous (partialReward D) := by
  unfold partialReward Layers.layerSum
  fun_prop

theorem prophet_beta (D : Law ι) {k n : ℕ} (hk : 0 < k) (hn : k < n) :
    D.prophet n k = n * betaAvg k (n-k) (partialReward D) := by
  let f := fun (r : ℕ) (y : ℝ) =>
    D.layers.height r * (min y (D.layers.prob r) * betaDensity k (n-k) y)
  have hf (r : ℕ) : Continuous (f r) := by
    have := betaDensity_cont k (n-k)
    unfold f
    fun_prop
  have hi : betaAvg k (n-k) (partialReward D) =
      ∑ r ∈ range D.layers.size, ∫ y in (0:ℝ)..1, f r y := by
    rw [← integral_finsetSum (fun r _ => (hf r).intervalIntegrable _ _)]
    apply integral_congr
    intro y _
    simp only [partialReward,Layers.layerSum,sum_mul,f,mul_assoc]
  rw [hi,D.prophet_layers,mul_sum,Layers.layerSum]
  apply sum_congr rfl
  intro r hr
  have hb : binCount n k (D.layers.prob r) =
      n * ∫ y in (0:ℝ)..1, min y (D.layers.prob r) * betaDensity k (n-k) y := by
    rw [same_density hk hn]
    exact SelectionUrn.Beta.beta_layer hk hn (D.layers.rank r (mem_range.mp hr))
  dsimp only [f]
  rw [hb,integral_const_mul (D.layers.height r)]
  ring

private theorem reward_expand (D : Law ι) (x : ι) :
    D.reward x = ∑ r ∈ range D.layers.size, if r < D.index x then D.layers.height r else 0 := by
  have hi : D.index x ≤ D.layers.size := D.index_le x
  rw [← sum_range_add_sum_Ico _ hi, sum_ite_of_true (fun _ h => mem_range.mp h),
    sum_ite_of_false (fun _ h => not_lt.mpr (mem_Ico.mp h).1),sum_const_zero,add_zero]
  rw [← D.level_index x,← D.base_level]
  rfl

/-- Any subset of labels with total mass at most q is a lower bound
on the partial reward over the highest q fraction. -/
theorem subset_partial (D : Law ι) (A : ι → Prop) [DecidablePred A]
    {q : ℝ} (hu : (∑ i, if A i then D.weight i else 0) ≤ q) :
    (∑ i, if A i then D.weight i * D.reward i else 0) ≤ partialReward D q := by
  have he (i : ι) : (if A i then D.weight i * D.reward i else 0) =
      ∑ r ∈ range D.layers.size, D.layers.height r *
        (if A i ∧ r < D.index i then D.weight i else 0) := by
    rw [reward_expand,mul_sum]
    by_cases h : A i
    · rw [if_pos h]
      apply sum_congr rfl
      intro r _
      simp only [h,true_and]
      split <;> ring
    · simp [h]
  rw [sum_congr rfl (fun i _ => he i),sum_comm,partialReward,Layers.layerSum]
  apply sum_le_sum
  intro r hr
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (D.layers.nonneg r (mem_range.mp hr))
  apply le_min
  · refine le_trans ?_ hu
    apply sum_le_sum
    intro i _
    by_cases ha : A i
    · simp only [ha,true_and,if_true]
      split
      · exact le_rfl
      · exact D.weight_nn i
    · simp [ha]
  · change _ ≤ D.tailProb r
    unfold Law.tailProb
    apply sum_le_sum
    intro i _
    by_cases hh : r < D.index i
    · simp only [hh,and_true,if_true]
      split
      · exact le_rfl
      · exact D.weight_nn i
    · simp [hh]

end SelectionStop

import StoppedFinite

/-!
# Finite i.i.d. test instances from the stopped potential

No assignment theorem or interchange of optimizations is needed.
-/

open Real Finset Selection.Midpoint
noncomputable section
namespace SelectionStop
namespace Potential

variable (D : Potential)

def law (k n : ℕ) {m : ℕ} (hm : 0 < m) : Law (Fin m) where
  weight := fun _ => 1/(m:ℝ)
  reward := fun i => D.reward k n m i.val
  weight_nn := fun _ => by positivity
  reward_nn := fun _ => D.reward_nonneg _ _ _ _
  total := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp

theorem online_bound {n k m : ℕ} (hm : 0 < m) {r j : ℕ} (hr : r ≤ n) (hj : j ≤ k) :
    (D.law k n hm).online r j ≤ D.V j r := by
  induction r generalizing j with
  | zero => rw [Law.online,D.zero_time]
  | succ r ih =>
    cases j with
    | zero => rw [Law.online,D.zero_slots]
    | succ j =>
      rw [Law.online]
      calc
        _ ≤ ∑ i : Fin m, (1/(m:ℝ))*max (D.V (j+1) r) (D.reward k n m i.val+D.V j r) := by
          apply sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left
            (max_le_max (ih (by omega) hj)
              (add_le_add_right (ih (by omega) (by omega : j ≤ k)) _)) (by positivity : (0:ℝ) ≤ 1/m)
        _ ≤ _ := by
          rw [← mul_sum,Fin.sum_univ_eq_sum_range
            (fun i => max (D.V (j+1) r) (D.reward k n m i+D.V j r))]
          refine (mul_le_mul_of_nonneg_left
            (D.bellman_sum (by omega : j ≤ k) (by omega : r ≤ n) hm)
            (by positivity : (0:ℝ) ≤ 1/m)).trans ?_
          exact le_of_eq (by field_simp)

private theorem sum_first {l m : ℕ} (hl : l ≤ m) (g : ℕ → ℝ) :
    (∑ i : Fin m, if i.val < l then g i.val else 0) = ∑ i ∈ range l, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < l then g i else 0),
    ← sum_range_add_sum_Ico _ hl, sum_ite_of_true (fun _ h => mem_range.mp h),
    sum_ite_of_false (fun _ h => not_lt.mpr (mem_Ico.mp h).1),sum_const_zero,add_zero]

theorem partial_bound (k n : ℕ) {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : l ≤ m)
    {y : ℝ} (hy : (l:ℝ)/m ≤ y) :
    D.cumulative k n m l ≤ partialReward (D.law k n hm) y := by
  let A := fun i : Fin m => i.val < l
  have hq : (∑ i : Fin m, if A i then (D.law k n hm).weight i else 0) ≤ y := by
    dsimp only [A,law]
    rw [sum_first hl (fun _ => 1/(m:ℝ)),sum_const,card_range,nsmul_eq_mul,← div_eq_mul_one_div]
    exact hy
  refine le_trans (le_of_eq ?_) (subset_partial _ A hq)
  dsimp only [A,law]
  rw [sum_first hl (fun i => 1/(m:ℝ)*D.reward k n m i),← mul_sum,reward_sum]
  field_simp

end Potential

theorem witness_prophet {k n : ℕ} (hk : 0 < k) (hn : k < n) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} (hm : 0 < m) :
    let D := stoppedPotential (share_pos hk (by omega : 0 < n)) (share_lt hn).le ha
    n * betaAvg k (n-k) (fun y => taper m y * (-test (share k n) a y)) ≤
      (D.law k n hm).prophet n k := by
  intro D
  rw [prophet_beta _ hk hn]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hc := betaDensity_cont k (n-k)
  have hf : Continuous (fun y => taper m y * (-test (share k n) a y) * betaDensity k (n-k) y) :=
    ((taper_cont m).mul (test_cont _ _).neg).mul hc
  have hg : Continuous (fun y => partialReward (D.law k n hm) y * betaDensity k (n-k) y) :=
    (partial_cont _).mul hc
  apply intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro y hy
  obtain ⟨hl,ht,_,_⟩ := floor_bounds hm hy
  apply mul_le_mul_of_nonneg_right _ (betaDensity_nonneg k (n-k) hy)
  exact (stopped_lower (share_pos hk (by omega)) (share_lt hn) ha k n hm hy).trans
    (D.partial_bound k n hm hl ht)

end SelectionStop

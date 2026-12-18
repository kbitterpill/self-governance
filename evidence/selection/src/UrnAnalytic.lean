import UrnComparison
import UrnMargin

/-!
# High-share layer guarantees with the analytic comparison

The scaled-loss bound and its explicit affine estimate hold without
any external analytic inputs. To compare with β, only the stated
stopped-Poisson inequality is used.
-/

open Real Set
noncomputable section
namespace SelectionUrn

private theorem budget_chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.302) :
    (0.2821 + 0.010*(39/28) + 0.4691*x/4)*0.4691 <
      (0.147+0.060*x)*(1-0.399*(0.4691*x)) := by
  linarith only [hu,mul_nonneg hx (sub_nonneg.mpr hu)]

/-- A single analytic estimate replaces the five rows of the old table. -/
theorem analytic_budget {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    scaledBudget n k < 0.147 + 0.060/√k := by
  let m := (k:ℝ)/n
  let x := 1/√(k:ℝ)
  have hk : (11:ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
  have hk' : (0:ℝ) < k := by linarith
  have hg : 0.78 ≤ m := (share_bounds hm hr).1
  have hf : m ≤ 1 := (share_bounds hm hr).2
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 0.302 := by
    rw [show x=1/√(k:ℝ) from rfl, one_div_le (by positivity) (by norm_num)]
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    linarith
  have hw : √(1-m) ≤ 0.4691 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hz : √((1-m)/k) ≤ 0.4691*x := by
    rw [Real.sqrt_div (sub_nonneg.mpr hf), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hw hx
  have hq : 0 < 2*m-1 := by linarith
  have he : 0.010*m/(2*m-1) ≤ 0.010*(39/28) := (div_le_iff₀ hq).mpr (by linarith)
  have hh : (0.060:ℝ)/√k = 0.060*x := div_eq_mul_one_div _ _
  unfold scaledBudget
  dsimp only
  rw [div_lt_iff₀ (normalizer_pos hm hr),hh]
  refine lt_of_le_of_lt ?_ ((budget_chord hx hu).trans_le ?_)
  · exact mul_le_mul (by change 0.2821 + 0.010*m/(2*m-1) + √((1-m)/k)/4 ≤ _; linarith only [he,hz])
      hw (Real.sqrt_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by change _ ≤ 1-0.399*√((1-m)/k); linarith only [hz])
      (by positivity)

theorem benchmark_nonneg {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    0 ≤ Beta.benchmark n k p := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  rw [Beta.beta_layer hk h hp]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one
    (fun _ hy => mul_nonneg (le_min hy.1 hp.1) (Beta.density_nonneg hk h hy)))

/-- Equation (U2) for the actual finite benchmark, including p=0. -/
theorem analytic_U2 {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    √k * (Beta.benchmark n k p - actualCoverage n k p) ≤
      scaledBudget n k * Beta.benchmark n k p :=
  scaled_loss hm hr hp.1 (Beta.benchmark_upper (by omega) (by omega) hp).1
    (Beta.benchmark_lower hm hr hp) (Beta.uncapped hm hr hp)

/-- No Poisson hypothesis is needed for this affine loss bound. -/
theorem analytic_loss {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    √k * (Beta.benchmark n k p - actualCoverage n k p) ≤
      (0.147+0.060/√k) * Beta.benchmark n k p :=
  (analytic_U2 hm hr hp).trans (mul_le_mul_of_nonneg_right
    (analytic_budget hm hr).le (benchmark_nonneg hm hr hp))

/-- The strengthened high-share margin, conditional on the stated
stopped-Poisson cost bound only. -/
theorem analytic_margin {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p β : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hβ : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β + 0.006/√k)*Beta.benchmark n k p ≤ actualCoverage n k p := by
  have hk : 0 < k := by omega
  have he := mul_le_mul_of_nonneg_right hβ (benchmark_nonneg hm hr hp)
  have hh := analytic_loss hm hr hp
  rw [add_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hh,he]

/-- The manuscript's common margin restricted to the high-share range. -/
theorem analytic_common_margin {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p β : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hβ : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β + 0.004*√k/n)*Beta.benchmark n k p ≤ actualCoverage n k p := by
  have hk : 0 < k := by omega
  have hn : 0 < n := by omega
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ β)
    (benchmark_nonneg hm hr hp)) (analytic_margin hm hr hp hβ)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]
  have h : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  linarith

end SelectionUrn

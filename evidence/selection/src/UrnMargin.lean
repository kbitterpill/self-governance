import UrnBudget

/-!
# From the corrected rule to the conditional layer margin

The assumptions explicitly separate the two-cutoff comparison, the
benchmark bounds and the Poisson witnesses from the finite urn proof.
No positivity assumption is imposed on the benchmark itself.
-/

open Real
noncomputable section
namespace SelectionUrn

private theorem scaled_shortfall {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p B : ℝ} (hp : 0 ≤ p) (hB : B ≤ (n:ℝ)*p)
    (hputs : B - fullCoverage n k p ≤ 0.010 * √(scaleSq n k)) :
    B - fullCoverage n k p ≤
      0.010 * ((k:ℝ)/n) / (2*((k:ℝ)/n)-1) * √(scaleSq n k) *
      min 1 (p / ((k:ℝ)/n)) := by
  let m := (k:ℝ)/n
  obtain ⟨ha,hb⟩ := share_bounds hm hr
  have hm' : 0 < m := by unfold m; linarith
  have hd : 0 < 2*m-1 := by unfold m; linarith
  change _ ≤ 0.010*m/(2*m-1) * √(scaleSq n k) * min 1 (p/m)
  by_cases hs : p ≤ 2*m-1
  · rw [coverage_floor (by omega : k ≤ n) hs]
    exact (sub_nonpos.mpr hB).trans (by positivity)
  have ht : (2*m-1)/m ≤ min 1 (p/m) := by
    apply le_min
    · exact (div_le_one hm').mpr (by unfold m; linarith)
    · exact div_le_div_of_nonneg_right (le_of_not_ge hs) hm'.le
  refine hputs.trans ?_
  calc
    _ = 0.010*m/(2*m-1) * √(scaleSq n k) * ((2*m-1)/m) := by
      field_simp
      rw [mul_div_cancel_right₀ _ (show m*2-1 ≠ 0 by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

private theorem scale_ratios {n k : ℕ} (hk : 0 < k) (h : k < n) :
    √(scaleSq n k) / k = √((1-(k:ℝ)/n)/k) ∧
    √(scaleSq n k) / √k = √(1-(k:ℝ)/n) := by
  have hn : 0 < n := by omega
  have hs := scaleSq_nonneg h.le
  constructor
  · have hh : (1-(k:ℝ)/n)/k = scaleSq n k / (k:ℝ)^2 := by
      unfold scaleSq
      field_simp
    rw [hh, Real.sqrt_div hs, Real.sqrt_sq (Nat.cast_nonneg _)]
  · rw [← Real.sqrt_div hs]
    congr 1
    unfold scaleSq
    field_simp

/-- Conditional (U2), multiplied by the benchmark so it also holds at
a zero layer. The last three hypotheses are the only external inputs. -/
theorem scaled_loss {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p B : ℝ} (hp : 0 ≤ p) (hB : B ≤ (n:ℝ)*p)
    (hstatic : ((k:ℝ)-0.399 * √(scaleSq n k)) * min 1 (p / ((k:ℝ)/n)) ≤ B)
    (hputs : B - fullCoverage n k p ≤ 0.010 * √(scaleSq n k)) :
    √k * (B - actualCoverage n k p) ≤ scaledBudget n k * B := by
  obtain ⟨_,hk,h,_⟩ := high_range hm hr
  let σ := √(scaleSq n k)
  let m := (k:ℝ)/n
  let T := min 1 (p/m)
  let a := 0.2821 + 0.010*m/(2*m-1) + (σ/k)/4
  let d := 1-0.399*(σ/k)
  obtain ⟨hz, hw⟩ := scale_ratios hk h
  have hd : 0 < d := by unfold d σ; rw [hz]; exact normalizer_pos hm hr
  have hb : scaledBudget n k = a * (σ/√k) / d := by
    unfold a d σ
    rw [hz, hw]
    rfl
  have hs : B - actualCoverage n k p ≤ a * σ * T := by
    have hu := scaled_shortfall hm hr hp hB hputs
    have hv := exhaustion_cost hk h.le hp
    calc
      _ = (B - fullCoverage n k p) + (fullCoverage n k p - actualCoverage n k p) := by ring
      _ ≤ _ := add_le_add hu hv
      _ = _ := by
        have he : scaleSq n k / (4*k:ℝ) = (σ/k)/4 * σ := by
          rw [show (σ/k)/4 * σ = σ^2/(4*k:ℝ) by field_simp]
          rw [show σ^2 = scaleSq n k from Real.sq_sqrt (scaleSq_nonneg h.le)]
        rw [he]
        unfold a m T σ
        ring
  have he : √k * (a*σ*T) = scaledBudget n k * (((k:ℝ)-0.399*σ)*T) := by
    have hk' : (0:ℝ) < k := by positivity
    have hscale : ((k:ℝ)-0.399*σ) = k*d := by unfold d; field_simp
    rw [hb,hscale]
    field_simp
    rw [Real.sq_sqrt hk'.le]
    ring
  refine (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left hstatic (budget_nonneg hm hr)

/-- The high-capacity guarantee at a layer. Its four external scalar
inputs are displayed in the statement, including the Poisson comparison. -/
theorem layer_margin {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {p B β : ℝ} (hp : 0 ≤ p) (hB : B ≤ (n:ℝ)*p)
    (hstatic : ((k:ℝ)-0.399 * √(scaleSq n k)) * min 1 (p / ((k:ℝ)/n)) ≤ B)
    (hputs : B - fullCoverage n k p ≤ 0.010 * √(scaleSq n k))
    (hβ : poissonFloor k ≤ √k * (1-β)) :
    (β + 0.0004/√k) * B ≤ actualCoverage n k p := by
  obtain ⟨_,hk,h,_⟩ := high_range hm hr
  have hp' := normalizer_pos hm hr
  rw [← (scale_ratios hk h).1] at hp'
  have hnorm : 0 ≤ (k:ℝ)-0.399 * √(scaleSq n k) := by
    field_simp at hp'
    linarith
  have hb : 0 ≤ B := (mul_nonneg hnorm (le_min zero_le_one (by positivity))).trans hstatic
  have hh := scaled_loss hm hr hp hB hstatic hputs
  have hg := ((add_lt_add_left (budget_table hm hr) (0.0004:ℝ)).le.trans
     (budget_gap k)).trans hβ
  have hgap := mul_le_mul_of_nonneg_right hg hb
  have hk' : (0:ℝ) < √k := by positivity
  rw [add_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hk']
  linarith only [hh, hgap]

end SelectionUrn

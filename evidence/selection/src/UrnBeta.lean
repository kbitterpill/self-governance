import UrnBinomial

/-!
# A normalized beta density and the finite benchmark

The beta density is a polynomial on [0,1]. Its survival function is
the Bernstein polynomial from UrnBinomial. Both the normalization and
the layer integral follow from explicit antiderivatives.
-/

open Set Real intervalIntegral
noncomputable section
namespace SelectionUrn.Beta

theorem density_formula {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    density n k p =
      ((n:ℝ)-1) * (n-2).choose (k-1) * p^(k-1) * (1-p)^(n-k-1) := by
  unfold density mass
  rw [show n-2-(k-1)=n-k-1 by omega]
  ring

theorem density_nonneg {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ density n k p := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  have hn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  rw [density_formula hk h]
  positivity

theorem density_cont (n k : ℕ) : Continuous (density n k) := by
  unfold density mass
  fun_prop

theorem benchmark_zero (n k : ℕ) : benchmark n k 0 = 0 := by
  rw [benchmark, bern_zero]
  simp

theorem benchmark_one {n k : ℕ} (h : k ≤ n) : benchmark n k 1 = k := by
  rw [benchmark, bern_one, min_eq_left h]

theorem survivor_zero {n k : ℕ} (hk : 0 < k) : survivor n k 0 = 1 := by
  rw [survivor, bern_zero, below, if_pos hk]

theorem survivor_one {n k : ℕ} (h : k < n) : survivor n k 1 = 0 := by
  rw [survivor, bern_one, below, if_neg (by omega)]

theorem density_tail {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    (∫ y in p..1, density n k y) = survivor n k p := by
  have hD := integral_eq_sub_of_hasDerivAt (a := p) (b := (1:ℝ))
    (f := survivor n k) (f' := fun y => -density n k y)
    (fun y _ => survivor_deriv hk h y) ((density_cont n k).neg.intervalIntegrable _ _)
  rw [integral_neg, survivor_one h] at hD
  linarith

theorem density_total {n k : ℕ} (hk : 0 < k) (h : k < n) :
    (∫ y in (0:ℝ)..1, density n k y) = 1 := by
  rw [density_tail hk h, survivor_zero hk]

theorem density_partial {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    (∫ y in (0:ℝ)..p, y * density n k y) =
      benchmark n k p / n - p * survivor n k p := by
  have hn : 0 < n := by omega
  let F := fun y => benchmark n k y / n - y * survivor n k y
  have hF (y : ℝ) : HasDerivAt F (y * density n k y) y := by
    have hd := ((benchmark_deriv hn k y).div_const (n:ℝ)).fun_sub
      ((hasDerivAt_id' y).fun_mul (survivor_deriv hk h y))
    convert hd using 1 <;> try rfl
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun y _ => hF y)
      ((continuous_id'.mul (density_cont n k)).intervalIntegrable _ _)]
  simp [F,benchmark_zero]

theorem density_mean {n k : ℕ} (hk : 0 < k) (h : k < n) :
    (∫ y in (0:ℝ)..1, y * density n k y) = (k:ℝ)/n := by
  rw [density_partial hk h, benchmark_one h.le, survivor_one h, mul_zero, sub_zero]

theorem density_min {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ y in (0:ℝ)..1, min y p * density n k y) = benchmark n k p / n := by
  have hc : Continuous (fun y => min y p * density n k y) := by have := density_cont n k; fun_prop
  have h1 : (∫ y in (0:ℝ)..p, min y p * density n k y) = ∫ y in (0:ℝ)..p, y * density n k y := by
    apply integral_congr
    intro y hy
    rw [uIcc_of_le hp.1] at hy
    simp only [min_eq_left hy.2]
  have h2 : (∫ y in p..1, min y p * density n k y) = ∫ y in p..1, p * density n k y := by
    apply integral_congr
    intro y hy
    rw [uIcc_of_le hp.2] at hy
    simp only [min_eq_right hy.1]
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p 1),
      h1,h2, integral_const_mul, density_tail hk h, density_partial hk h, sub_add_cancel]

/-- The manuscript's identity (5), with the finite sum and the
normalized beta integral both specified. -/
theorem beta_layer {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    benchmark n k p = n * (∫ y in (0:ℝ)..1, min y p * density n k y) := by
  have hn : 0 < n := by omega
  rw [density_min hk h hp]
  field_simp

theorem benchmark_upper {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    benchmark n k p ≤ n*p ∧ benchmark n k p ≤ k := by
  have hn : 0 < n := by omega
  have hc : Continuous (fun y => min y p * density n k y) := by have := density_cont n k; fun_prop
  have ha := integral_mono_on (μ := MeasureTheory.volume) (zero_le_one : (0:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) (((density_cont n k).intervalIntegrable _ _).const_mul p)
    (fun y hy => mul_le_mul_of_nonneg_right (min_le_right y p) (density_nonneg hk h hy))
  have hq : Continuous (fun y => y * density n k y) := by have := density_cont n k; fun_prop
  have hb := integral_mono_on (μ := MeasureTheory.volume) (zero_le_one : (0:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
    (fun y hy => mul_le_mul_of_nonneg_right (min_le_left y p) (density_nonneg hk h hy))
  rw [density_min hk h hp, integral_const_mul, density_total hk h, mul_one] at ha
  rw [density_min hk h hp, density_mean hk h] at hb
  exact ⟨by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ha,
    (div_le_div_iff_of_pos_right (by positivity)).mp hb⟩

theorem benchmark_anchor {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    benchmark n k ((k:ℝ)/n) * min 1 (p/((k:ℝ)/n)) ≤ benchmark n k p := by
  have hn : 0 < n := by omega
  let m := (k:ℝ)/n
  let T := min 1 (p/m)
  have hm : m ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold m; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h.le)⟩
  have hm' : 0 < m := by unfold m; positivity
  have hT : 0 ≤ T := le_min zero_le_one (div_nonneg hp.1 hm.1)
  have hq : ∀ y ∈ Icc (0:ℝ) 1, T * min y m ≤ min y p := by
    intro y hy
    apply le_min
    · exact (mul_le_of_le_one_left (le_min hy.1 hm.1) (min_le_left _ _)).trans (min_le_left _ _)
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hT).trans
        ((le_div_iff₀ hm').mp (min_le_right _ _))
  have hc : Continuous (fun y => min y m * density n k y) := by have := density_cont n k; fun_prop
  have hd : Continuous (fun y => min y p * density n k y) := by have := density_cont n k; fun_prop
  have hi := integral_mono_on (μ := MeasureTheory.volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((hc.intervalIntegrable _ _).const_mul T) (hd.intervalIntegrable _ _) (by
      intro y hy
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hq y hy) (density_nonneg hk h hy))
  rw [integral_const_mul, density_min hk h hm, density_min hk h hp, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity), mul_comm] at hi
  exact hi

end SelectionUrn.Beta

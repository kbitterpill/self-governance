import UrnStirling
import UrnMaximum

/-!
# The beta stop-loss ODE

With y=(k+a σ t)/n and a=±1 the two stop losses, on their support,
are values of one polynomial G(t). Its second derivative is the
density in the transformed variable. The differential identity is
obtained from the first integral in UrnFlux.
-/

open Real Set
noncomputable section
namespace SelectionUrn.Beta

def atStrike (n k : ℕ) (a t : ℝ) : ℝ := ((k:ℝ)+a*sigma n k*t)/n

def potential (n k : ℕ) (a t : ℝ) : ℝ :=
  ((k:ℝ)-benchmark n k (atStrike n k a t))/sigma n k + (a-1)/2*t

def slopeG (n k : ℕ) (a t : ℝ) : ℝ :=
  -a * survivor n k (atStrike n k a t) + (a-1)/2

def densityG (n k : ℕ) (a t : ℝ) : ℝ :=
  sigma n k / n * density n k (atStrike n k a t)

def weight (n k : ℕ) (a t : ℝ) : ℝ :=
  n * (atStrike n k a t * (1-atStrike n k a t)) / (sigma n k)^2

theorem atStrike_scale {n : ℕ} (hn : 0 < n) (k : ℕ) (a t : ℝ) :
    n * atStrike n k a t - k = a*sigma n k*t := by
  rw [atStrike, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

private theorem strike_deriv (n k : ℕ) (a t : ℝ) :
    HasDerivAt (atStrike n k a) (a*sigma n k/n) t := by
  have hd := ((((hasDerivAt_id' t).const_mul (a*sigma n k)).const_add (k:ℝ)).div_const (n:ℝ))
  convert hd using 1 <;> try rfl
  ring

theorem potential_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) (a t : ℝ) :
    HasDerivAt (potential n k a) (slopeG n k a t) t := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  have hd := (benchmark_deriv hn k (atStrike n k a t)).comp t (strike_deriv n k a t)
  have he := ((hd.const_sub (k:ℝ)).div_const (sigma n k)).fun_add
    ((hasDerivAt_id' t).const_mul ((a-1)/2))
  convert he using 1 <;> try rfl
  unfold slopeG
  field_simp

theorem slopeG_deriv {n k : ℕ} (hk : 0 < k) (h : k < n)
    {a : ℝ} (ha : a^2=1) (t : ℝ) :
    HasDerivAt (slopeG n k a) (densityG n k a t) t := by
  have hd := (survivor_deriv hk h (atStrike n k a t)).comp t (strike_deriv n k a t)
  convert (hd.const_mul (-a)).add_const ((a-1)/2) using 1 <;> try rfl
  unfold densityG
  linear_combination -(sigma n k / n * density n k (atStrike n k a t)) * ha

theorem potential_ode {n k : ℕ} (hk : 0 < k) (h : k < n) (a t : ℝ) :
    weight n k a t * densityG n k a t + t * slopeG n k a t - potential n k a t = 0 := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  have hf := benchmark_identity hk h (atStrike n k a t)
  rw [atStrike_scale hn] at hf
  have hw : weight n k a t * densityG n k a t = flux n k (atStrike n k a t) / sigma n k := by
    unfold weight densityG flux
    field_simp
  rw [hw, slopeG, potential]
  field_simp
  linarith only [hf]

theorem potential_zero {n k : ℕ} (hk : 0 < k) (h : k < n) (a : ℝ) :
    potential n k a 0 = sigma n k * mass n k ((k:ℝ)/n) := by
  have hs := sigma_pos hk h
  rw [potential, atStrike, mul_zero, add_zero, central_gap hk h, mul_zero, add_zero,
    ← sigma_sq h.le]
  field_simp

theorem sign_cases {a : ℝ} (ha : a^2=1) : a=1 ∨ a= -1 := by
  have he : (a-1)*(a+1)=0 := by linarith
  rcases mul_eq_zero.mp he with he|he
  · left; linarith
  · right; linarith

theorem potential_nonneg {n k : ℕ} (hk : 0 < k) (h : k < n)
    {a t : ℝ} (ha : a^2=1) (hp : atStrike n k a t ∈ Icc (0:ℝ) 1) :
    0 ≤ potential n k a t := by
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  obtain ⟨hu,hv⟩ := benchmark_upper hk h hp
  have hq := atStrike_scale hn k a t
  unfold potential
  rcases sign_cases ha with rfl|rfl
  · simp only [sub_self, zero_div, zero_mul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hv) hs.le
  · field_simp
    linarith only [hu,hq]

theorem weight_factors {n k : ℕ} (hk : 0 < k) (h : k < n) (a t : ℝ) :
    weight n k a t =
      (1+a*(sigma n k/k)*t) * (1-a*(sigma n k/(n-k:ℝ))*t) := by
  have hn : 0 < n := by omega
  have hr : 0 < (n-k:ℝ) := sub_pos.mpr (by exact_mod_cast h)
  rw [weight, sigma_sq h.le, scaleSq, atStrike]
  field_simp
  ring

theorem sigma_ratios {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    sigma n k / k ≤ 0.58 ∧ sigma n k / (n-k:ℝ) ≤ 0.58 := by
  have hk : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hn : 0 < n := by omega
  have hr' : (3:ℝ) ≤ (n-k:ℝ) := le_sub_iff_add_le.mpr (by exact_mod_cast (show 3+k ≤ n by omega))
  have hkn : (n-k:ℝ) ≤ k := sub_le_iff_le_add.mpr (by exact_mod_cast (show n ≤ k+k by omega))
  have hs : 0 ≤ sigma n k := Real.sqrt_nonneg _
  have hv : sigma n k ^ 2 ≤ (n-k:ℝ) := by
    rw [sigma_sq (by omega : k ≤ n), scaleSq, div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((n:ℝ)-k)]
  have hp : sigma n k / (n-k:ℝ) ≤ 0.58 := by
    rw [div_le_iff₀ (by linarith : 0 < (n-k:ℝ))]
    nlinarith only [hv,hs,hr',mul_nonneg (show 0 ≤ (n-k:ℝ) by linarith)
      (sub_nonneg.mpr hr')]
  exact ⟨(div_le_div_of_nonneg_left hs (by linarith) hkn).trans hp,hp⟩

theorem weight_lower {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a : ℝ} (ha : a^2=1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1.6) :
    1-0.58*t ≤ weight n k a t := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  have hs := sigma_pos hk h
  have hv : 0 < (n-k:ℝ) := sub_pos.mpr (by exact_mod_cast h)
  obtain ⟨hu,hw⟩ := sigma_ratios hm hr
  have ht' := ht.1
  have hl : 0 ≤ 1-0.58*t := by linarith [ht.2]
  rw [weight_factors hk h]
  rcases sign_cases ha with rfl|rfl
  · simp only [one_mul]
    have h1 : 1-0.58*t ≤ 1-sigma n k/(n-k:ℝ)*t :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hw ht') 1
    exact h1.trans (le_mul_of_one_le_left (hl.trans h1) (by
      exact le_add_of_nonneg_right (by positivity)))
  · simp only [neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    have h1 : 1-0.58*t ≤ 1-sigma n k/k*t :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hu ht') 1
    exact h1.trans (le_mul_of_one_le_right (hl.trans h1) (by
      exact le_add_of_nonneg_right (by positivity)))

theorem strike_mem {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a : ℝ} (ha : a^2=1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1.6) :
    atStrike n k a t ∈ Icc (0:ℝ) 1 := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  have hn : 0 < n := by omega
  have hs := sigma_pos hk h
  have hw := weight_lower hm hr ha ht
  have hw' : 0 < weight n k a t := by linarith [ht.2]
  rw [weight, lt_div_iff₀ (by positivity), zero_mul] at hw'
  have hp := pos_of_mul_pos_right hw' (Nat.cast_nonneg (α := ℝ) n)
  exact ⟨by nlinarith [sq_nonneg (atStrike n k a t)],
         by nlinarith [sq_nonneg (1-atStrike n k a t)]⟩

theorem potential_barrier {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n)
    {a : ℝ} (ha : a^2=1) :
    ∀ t ∈ Icc (0:ℝ) 1.6, Barrier.lower t ≤ potential n k a t := by
  have hk : 0 < k := by omega
  have h : k < n := by omega
  apply Barrier.compare (potential_deriv hk h a) (slopeG_deriv hk h ha)
    (fun _ ht => weight_lower hm hr ha ht) (potential_ode hk h a)
  · rw [potential_zero hk h]
    exact (scaled_mass_bounds hm hr).1.le
  · exact potential_nonneg hk h ha (strike_mem hm hr ha ⟨by norm_num,le_rfl⟩)

end SelectionUrn.Beta

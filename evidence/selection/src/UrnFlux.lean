import UrnBeta

/-!
# The exact beta differential identity

The weighted density is a scalar multiple of the central binomial
mass at the same parameter. Its derivative recovers the stop-loss
equation on both sides of the mean.
-/

noncomputable section
namespace SelectionUrn.Beta

def flux (n k : ℕ) (p : ℝ) : ℝ := p*(1-p)*density n k p

private theorem flux_monomial {n k : ℕ} (hk : 0 < k) (h : k < n) :
    flux n k = fun p => ((n:ℝ)-1) * (n-2).choose (k-1) * p^k * (1-p)^(n-k) := by
  funext p
  rw [flux, density_formula hk h,
    show p^k = p^(k-1)*p by rw [← pow_succ, Nat.sub_add_cancel hk],
    show (1-p)^(n-k) = (1-p)^(n-k-1)*(1-p) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

private theorem flux_coeff {n k : ℕ} (hk : 0 < k) (h : k < n) :
    ((n:ℝ)-1) * (n-2).choose (k-1) = scaleSq n k * n.choose k := by
  have hn : 0 < n := by omega
  have hu : ((n:ℝ)-1) * (n-2).choose (k-1) = (n-1).choose k * (k:ℝ) := by
    have hh := Nat.add_one_mul_choose_eq (n-2) (k-1)
    rw [show n-2+1=n-1 by omega, Nat.sub_add_cancel hk] at hh
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn]
    exact_mod_cast hh
  have hv : (n-1).choose k * (n:ℝ) = (n.choose k:ℝ) * ((n:ℝ)-k) := by
    have hh := Nat.choose_mul_succ_eq (n-1) k
    rw [Nat.sub_add_cancel hn] at hh
    rw [← Nat.cast_sub h.le]
    exact_mod_cast hh
  rw [hu,scaleSq]
  field_simp
  linear_combination hv

theorem flux_mass {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    flux n k p = scaleSq n k * mass n k p := by
  rw [flux_monomial hk h, flux_coeff hk h]
  unfold mass
  ring

theorem flux_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    HasDerivAt (flux n k) (((k:ℝ)-n*p) * density n k p) p := by
  have hd := (((hasDerivAt_id' p).fun_pow k).const_mul
    (((n:ℝ)-1)*(n-2).choose (k-1))).fun_mul (((hasDerivAt_id' p).const_sub 1).fun_pow (n-k))
  rw [flux_monomial hk h, density_formula hk h]
  convert hd using 1 <;> try rfl
  rw [Nat.cast_sub h.le,
    show p^k = p^(k-1)*p by rw [← pow_succ, Nat.sub_add_cancel hk],
    show (1-p)^(n-k) = (1-p)^(n-k-1)*(1-p) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

/-- First integral of the beta differential equation, valid also
at the support endpoints. -/
theorem benchmark_identity {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    benchmark n k p - (n*p-(k:ℝ))*survivor n k p + flux n k p = k := by
  have hn : 0 < n := by omega
  let F := fun y => benchmark n k y - (n*y-(k:ℝ))*survivor n k y + flux n k y
  have hF (y : ℝ) : HasDerivAt F 0 y := by
    have hd := ((benchmark_deriv hn k y).fun_sub
      ((((hasDerivAt_id' y).const_mul (n:ℝ)).sub_const (k:ℝ)).fun_mul
      (survivor_deriv hk h y))).fun_add (flux_deriv hk h y)
    convert hd using 1 <;> try rfl
    ring
  have hc : F p = F 0 := is_const_of_deriv_eq_zero
    (fun y => (hF y).differentiableAt) (fun y => (hF y).deriv) p 0
  change F p = _
  rw [hc]
  simp [F, benchmark_zero, survivor_zero hk, flux]

theorem central_gap {n k : ℕ} (hk : 0 < k) (h : k < n) :
    (k:ℝ)-benchmark n k ((k:ℝ)/n) = scaleSq n k * mass n k ((k:ℝ)/n) := by
  have hn : 0 < n := by omega
  have hf := benchmark_identity hk h ((k:ℝ)/n)
  rw [flux_mass hk h, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), sub_self, zero_mul] at hf
  linarith

end SelectionUrn.Beta

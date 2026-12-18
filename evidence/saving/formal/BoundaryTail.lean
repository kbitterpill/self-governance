import LowSaving

/-!
At the benchmark a strict upper bound on all sufficiently large normalized
current payoffs forces the limsup N of normalized values below the holding
value. Thus the auxiliary optimum is strictly below one. On that smaller
range the strict inequality at R supplied by finiteness still suffices.

The argument adapts StrictSaving.no_dissaving_tail to the equality case.
The private powers, strict_objective and uniform_upper lemmas below are
reproduced from StrictSaving.lean. No extra policy regularity is assumed.
-/

open Set Filter
namespace GlobalStrictSaving.Market
namespace BoundaryTail

private lemma powers {x d γ : ℝ} (hx : 0 < x) (hdγ : d + γ = 1) :
    x ^ d * x ^ γ = x := by rw [← Real.rpow_add hx, hdγ, Real.rpow_one]

private lemma strict_objective {R η N γ d P p : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hdγ : d + γ = 1)
    (hP : 0 < P) (hPR : P < R) (hPe : P ^ γ = η * N * (R-P) ^ γ)
    (hp : 0 ≤ p) (hpR : p < R) (hne : p ≠ P) :
    (R-p)^d + η * N * p^d < (R-P)^d + η * N * P^d := by
  have hR : 0 < R := by linarith
  have hc : 0 < R-P := by linarith
  have hcp : 0 < R-p := by linarith
  let a := (R-P)/R
  let b := P/R
  let x := (R-p)/(R-P)
  let y := p/P
  have ha : 0 < a := div_pos hc hR
  have hb : 0 < b := div_pos hP hR
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have hx : 0 ≤ x := (div_pos hcp hc).le
  have hy : 0 ≤ y := div_nonneg hp hP.le
  have hxy : x ≠ y := by
    intro he
    have hh := (div_eq_div_iff hc.ne' hP.ne').mp he
    exact hne (mul_left_cancel₀ hR.ne' (show R*p=R*P by linarith))
  have hcent : a*x+b*y=1 := by unfold a x b y; field_simp; ring
  have hj := (Real.strictConcaveOn_rpow hd hd1).2
    (show x ∈ Ici (0 : ℝ) from hx) (show y ∈ Ici (0 : ℝ) from hy) hxy ha hb hab
  simp only [smul_eq_mul, hcent, Real.one_rpow] at hj
  have hmul := mul_lt_mul_of_pos_left hj hR
  have hax : R * (a * x ^ d) = (R-p)^d * (R-P)^γ := by
    unfold a x
    rw [Real.div_rpow hcp.le hc.le]
    have hpd := powers hc hdγ
    have hpos := Real.rpow_pos_of_pos hc d
    field_simp
    nlinarith [congrArg (fun z => (R-p)^d*z) hpd]
  have hby : R * (b * y ^ d) = p^d * P^γ := by
    unfold b y
    rw [Real.div_rpow hp hP.le]
    have hpd := powers hP hdγ
    have hpos := Real.rpow_pos_of_pos hP d
    field_simp
    nlinarith [congrArg (fun z => p^d*z) hpd]
  rw [mul_add, hax, hby, mul_one] at hmul
  have heq : η * N * P^d * (R-P)^γ = P := by
    calc
      _ = P^d * (η*N*(R-P)^γ) := by ring
      _ = _ := by rw [← hPe, powers hP hdγ]
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hc.le γ)
  rw [add_mul, add_mul, heq, powers hc hdγ]
  rw [hPe] at hmul
  linarith

private lemma uniform_upper
    {v : ℝ → ℝ} {C N d ε : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hd : 0 < d) (hε : 0 < ε)
    (hglobal : ∀ x, 0 ≤ x → v x ≤ C)
    (htail : ∀ᶠ x in atTop, v x < N + ε) :
    ∀ᶠ x in atTop, ∀ p ∈ Icc (0 : ℝ) 1,
        v (p*x)*p^d ≤ N*p^d + ε := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp htail
  let t := (ε/C)^(d⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hε hC) _
  have he : C*t^d = ε := by
    unfold t
    rw [Real.rpow_inv_rpow (div_pos hε hC).le hd.ne']
    field_simp
  filter_upwards [eventually_ge_atTop (X/t), eventually_ge_atTop (0 : ℝ)] with x hx hx0
  intro p hp
  have h0 : 0 ≤ p := hp.1
  have hq := Real.rpow_nonneg h0 d
  by_cases hp' : p ≤ t
  · have hv := mul_le_mul_of_nonneg_right (hglobal (p*x) (mul_nonneg h0 hx0)) hq
    have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hp' hd.le) hC.le
    linarith [mul_nonneg hN.le hq]
  · have hpx : X ≤ p*x := by
      have ht' := (div_le_iff₀ ht).mp hx
      exact ht'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hp') hx0)
    have hv := mul_le_mul_of_nonneg_right (hX _ hpx).le hq
    have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_one h0 hp.2 hd.le) hε.le
    linarith

variable {P : Market}

/-- At equality, finiteness gives a strict tangent comparison at R.
It implies the required strict bound at every ratio below one. -/
private lemma small_ratio (eq : P.η*P.B = 1-P.δ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    t^P.γ < P.η*P.R + (P.δ-P.η)*t := by
  have hd : P.d + P.γ = 1 := sub_add_cancel _ _
  have htangent (x : ℝ) (hx : 0 ≤ x) : x^P.γ ≤ P.d + P.γ*x := by
    have h := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
      (zero_le_one : (0:ℝ) ≤ 1) hx hd
    simpa only [Real.one_rpow, one_mul, mul_one] using h
  have hc := mul_lt_mul_of_pos_right P.finite (Real.rpow_pos_of_pos P.return_pos P.γ)
  change P.δ*P.R^P.d*P.R^P.γ < 1*P.R^P.γ at hc
  rw [mul_assoc, powers P.return_pos hd, one_mul] at hc
  have hs : P.δ-P.η < P.γ := by
    apply lt_of_mul_lt_mul_right _ P.B_pos.le
    unfold B at eq ⊢
    linarith only [eq, hc, hd, htangent P.R P.return_pos.le]
  unfold B at eq
  linarith only [eq, hd, htangent t ht, mul_lt_mul_of_pos_right hs (sub_pos.mpr ht1)]

/-- A zero of the first-order condition in (0,1). The upper endpoint
is excluded by the strict loss relative to the holding value. -/
private lemma price (eq : P.η*P.B = 1-P.δ) {N : ℝ} (hN : 0 < N)
    (hcap : N < P.B^P.d/(1-P.δ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t^P.γ = P.η*N*(P.R-t)^P.γ := by
  let f := fun t : ℝ => t^P.γ-P.η*N*(P.R-t)^P.γ
  have hpow := Real.continuous_rpow_const P.gamma_pos.le
  have hc : Continuous f :=
    hpow.sub (continuous_const.mul (hpow.comp (continuous_const.sub continuous_id)))
  have h0 : f 0 < 0 := by
    simp only [f, Real.zero_rpow P.gamma_pos.ne', sub_zero]
    exact sub_neg.mpr (mul_pos (mul_pos P.η_pos hN) (Real.rpow_pos_of_pos P.return_pos _))
  have h1 : 0 < f 1 := by
    have hd : P.d + P.γ = 1 := sub_add_cancel _ _
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcap P.η_pos)
      (Real.rpow_pos_of_pos P.B_pos P.γ)
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_assoc P.η (P.B^P.d),
      powers P.B_pos hd, eq, div_self P.gap.ne'] at hm
    change 0 < (1:ℝ)^P.γ - P.η*N*P.B^P.γ
    rw [Real.one_rpow]
    exact sub_pos.mpr hm
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h0.le, h1.le⟩)
  exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; exact h0.ne he),
    lt_of_le_of_ne ht.2 (by rintro rfl; exact h1.ne' he), sub_eq_zero.mp he⟩

/-- At the maximizing choice t the accounting upper bound is strictly
smaller. At all other choices the strict objective comparison applies.
Compactness makes the resulting shortfall uniform over the entire interval. -/
private lemma gap (eq : P.η*P.B = 1-P.δ) {N : ℝ} (hN : 0 < N)
    (hcap : N < P.B^P.d/(1-P.δ)) :
    ∃ t b : ℝ, 0 < t ∧ t < P.R ∧ b < (P.R-t)^P.d + P.η*N*t^P.d ∧
      ∀ p ∈ Icc (0:ℝ) 1, min ((P.R-p)^P.d + P.η*N*p^P.d)
        (P.β*N+(1-P.β)*(P.R-p)^P.d) ≤ b := by
  obtain ⟨t, ht, ht1, he⟩ := price eq hN hcap
  have htR := ht1.trans P.return_gt
  have hd : P.d + P.γ = 1 := sub_add_cancel _ _
  let f := fun p : ℝ => min ((P.R-p)^P.d + P.η*N*p^P.d)
    (P.β*N+(1-P.β)*(P.R-p)^P.d)
  have hc : Continuous f := by
    have hw := Real.continuous_rpow_const P.d_pos.le
    have hu : Continuous (fun p : ℝ => (P.R-p)^P.d) :=
      hw.comp (continuous_const.sub continuous_id)
    exact (hu.add (continuous_const.mul hw)).min (continuous_const.add (continuous_const.mul hu))
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  refine ⟨t, f p, ht, htR, ?_, fun z hz => hpm hz⟩
  by_cases hs : p = t
  · subst p
    apply lt_of_le_of_lt (min_le_right _ _)
    have h1 := small_ratio eq ht.le ht1
    have hC := sub_pos.mpr htR
    have hM : N < (P.R-t)^P.d + P.δ*N*t^P.d := by
      apply lt_of_mul_lt_mul_right _ (mul_nonneg P.η_pos.le (Real.rpow_nonneg hC.le P.γ))
      have hx : t^P.d * (P.η*N*(P.R-t)^P.γ) = t := by rw [← he, powers ht hd]
      have hy := powers hC hd
      rw [he] at h1
      linear_combination h1 - P.δ*hx - P.η*hy
    unfold η
    have hβ := P.beta_pos
    linear_combination P.β*hM
  · exact lt_of_le_of_lt (min_le_left _ _)
      (strict_objective P.d_pos P.d_lt hd ht htR he hp.1 (hp.2.trans_lt P.return_gt) hs)

end BoundaryTail

/-- At the benchmark no tail of the normalized current payoff lies
uniformly below the value obtained by holding forever. -/
theorem no_low_tail {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    (eq : P.η*P.B = 1-P.δ) {c : ℝ}
    (hc : c < P.B^P.d + P.η * (P.B^P.d/(1-P.δ))) :
    ¬ (∀ᶠ k in Filter.atTop, P.w g k ≤ c) := by
  intro htail
  -- Holding for one period caps v strictly below its holding benchmark.
  have hcap : (c-P.B^P.d)/P.η < P.B^P.d/(1-P.δ) := by
    apply (div_lt_iff₀' P.η_pos).mpr
    linarith only [hc]
  have hbound : ∀ᶠ k in atTop, P.v g k ≤ (c-P.B^P.d)/P.η := by
    filter_upwards [htail, e.deviation 1 one_pos P.return_gt] with k hk hd
    rw [Real.one_rpow, one_mul, mul_one] at hd
    apply (le_div_iff₀' P.η_pos).mpr
    unfold B
    linarith only [hd, hk]
  have hfall : ∀ᶠ k in atTop, ratio g k ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hbound, eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ)]
      with k hv hk hp
    refine ⟨(e.feasible.ratio_bounds hk hp).1, (div_le_one hp).mpr ?_⟩
    by_contra! h
    have hs : P.B^P.d/(1-P.δ) ≤ P.v g k := by
      unfold v
      rw [if_pos hk]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hp P.d)).mpr
      rw [div_mul_eq_mul_div, ← Real.mul_rpow P.B_pos.le hp.le]
      exact e.value_if_save hk h.le
    exact (hv.trans_lt hcap).not_ge hs
  -- The policy's actual discounted sum supplies both required bounds.
  let N := limsup (P.v g) atTop
  have hbu : IsBoundedUnder (· ≤ ·) atTop (P.v g) :=
    isBoundedUnder_of_eventually_le hbound
  have hlower : ∀ᶠ k in atTop, P.B^P.d ≤ P.v g k := by
    filter_upwards [eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ)]
      with k hk hp using e.lower hk hp
  have hco := isCoboundedUnder_le_of_eventually_le atTop hlower
  have hN : 0 < N := (Real.rpow_pos_of_pos P.B_pos P.d).trans_le
    (le_limsup_of_frequently_le hlower.frequently hbu)
  have hNcap : N < P.B^P.d/(1-P.δ) := (limsup_le_of_le hco hbound).trans_lt hcap
  obtain ⟨t, b, ht, htR, hgap, hsup⟩ := BoundaryTail.gap eq hN hNcap
  let ε := ((P.R-t)^P.d + P.η*N*t^P.d - b)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hv : ∀ᶠ k in atTop, P.v g k < N + ε :=
    eventually_lt_of_limsup_lt (show N < N+ε by linarith) hbu
  have hu := BoundaryTail.uniform_upper P.ceiling_pos hN P.d_pos hε e.feasible.upper hv
  -- The uniform bound covers small ratios even if the successor is bounded.
  have hlow : ∀ᶠ k in atTop, P.w g k ≤ b + ε := by
    filter_upwards [hfall, hv, hu, eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ)]
      with k hpk hvt hunif hk hp
    have hw := e.feasible.identities hk hp
    have h1 := hunif _ hpk
    rcases min_le_iff.mp (hsup _ hpk) with hm | hm
    · have hη := (P.η_lt.trans P.delta_lt).le
      linarith only [hw.1, hm, mul_le_mul_of_nonneg_left h1 P.η_pos.le,
        mul_le_mul_of_nonneg_right hη hε.le]
    · linarith only [hw.2, hm, mul_le_mul_of_nonneg_left hvt.le P.beta_pos.le,
        mul_le_mul_of_nonneg_right P.beta_lt.le hε.le]
  -- Reach a state near the limsup by deviating to the fixed ratio t.
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlow.and (e.deviation t ht htR))
  have hcost := mul_pos P.η_pos (Real.rpow_pos_of_pos ht P.d)
  have hf : ∃ᶠ y in atTop, N - ε/(P.η*t^P.d) < P.v g y :=
    frequently_lt_of_lt_limsup hco (show N - ε/(P.η*t^P.d) < N from
      sub_lt_self _ (div_pos hε hcost))
  obtain ⟨y, hy, hny⟩ := frequently_atTop.mp hf (X*t)
  obtain ⟨hup, hdown⟩ := hX (y/t) ((le_div_iff₀ ht).mpr hy)
  rw [mul_div_cancel₀ _ ht.ne'] at hdown
  have hiy : (N-P.v g y)*(P.η*t^P.d) < ε := (lt_div_iff₀ hcost).mp (by linarith only [hny])
  unfold ε at hup hiy
  linarith only [hup, hdown, hiy, hgap]

#print axioms no_low_tail

end GlobalStrictSaving.Market

import GlobalStrictSaving

/-!
A local deviation test for stationary saving. The comparison uses the
actual equilibrium continuation at the intermediate balance. It does not
require that the successor accept instructions about a further action.
-/

namespace GlobalStrictSaving.Market

variable {P : Market} {g : ℝ → ℝ}

/-- Holding once would give strictly more current consumption than saving.
Optimality forces the ordinary value above the holding benchmark. -/
theorem Equilibrium.strict_benchmark (e : P.Equilibrium g) {k : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hs : k < g k) :
    P.B ^ P.d / (1-P.δ) < P.v g k := by
  have hi := e.ic hk hk (P.keep_feasible hk)
  rw [P.hold_eq, e.feasible.accounting hk] at hi
  have hpow : P.flow g k < (P.B*k)^P.d :=
    Real.rpow_lt_rpow (sub_nonneg.mpr (e.feasible _ hk).2)
      (by rw [← P.hold_eq]; exact sub_lt_sub_left hs _) P.d_pos
  have hu := mul_lt_mul_of_pos_left hpow (sub_pos.mpr P.beta_lt)
  have hstrict : P.hold k < P.V g k := by
    apply lt_of_mul_lt_mul_left _ (mul_pos P.beta_pos P.gap).le
    unfold η at hi
    have he := congrArg (fun z => P.β*z) (P.hold_id k)
    linarith only [hi, hu, he]
  unfold v
  rw [if_pos hk]
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hp P.d)).mpr
  rw [div_mul_eq_mul_div, ← Real.mul_rpow P.B_pos.le hp.le]
  exact hstrict

/-- At a larger balance the old action is still feasible. Optimal actions
are ordered, so the current flow increases by at most the gain from this
old action. Accounting then gives a lower bound on the change in V. -/
private lemma value_gain (e : P.Equilibrium g) {k l : ℝ}
    (hk : P.a ≤ k) (hkl : k ≤ l) :
    (P.R*l - g k)^P.d - P.flow g k ≤ P.V g l - P.V g k := by
  have hl := hk.trans hkl
  have hi := e.ic hl (e.feasible _ hk).1
    ((e.feasible _ hk).2.trans (mul_le_mul_of_nonneg_left hkl P.return_pos.le))
  rw [e.feasible.accounting hl] at hi
  have hflow : P.flow g l ≤ (P.R*l - g k)^P.d :=
    Real.rpow_le_rpow (sub_nonneg.mpr (e.feasible _ hl).2)
      (sub_le_sub_left (e.ordered hk hkl) _) P.d_pos.le
  have hu := mul_le_mul_of_nonneg_left hflow (sub_nonneg.mpr P.beta_lt.le)
  have hw := e.feasible.accounting hk
  unfold W at hw
  apply le_of_mul_le_mul_left _ P.beta_pos
  linarith only [hi, hu, hw]

/-- Compare with every intermediate balance from k through g(k), both
endpoints included. The resulting necessary inequality uses only the
normalized value and action at the initial balance. -/
theorem Equilibrium.two_date_necessary (e : P.Equilibrium g) {k y : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hy : 1 ≤ y) (hyt : y ≤ ratio g k) :
    (P.R-y)^P.d + P.η*(P.R*y-ratio g k)^P.d ≤
      P.β*(1-P.δ)*P.v g k + (1-P.β+P.η)*(P.R-ratio g k)^P.d := by
  obtain ⟨_, hR, he⟩ := e.feasible.ratio_bounds hk hp
  have hyR := hyt.trans hR
  have hky : k ≤ y*k := le_mul_of_one_le_left hp.le hy
  have hRy : ratio g k ≤ P.R*y := hR.trans (le_mul_of_one_le_right P.return_pos.le hy)
  have hi := e.ic hk (hk.trans hky) (mul_le_mul_of_nonneg_right hyR hp.le)
  rw [e.feasible.accounting hk] at hi
  have hu := mul_le_mul_of_nonneg_left (value_gain e hk hky) P.η_pos.le
  have bound : (P.R*k-y*k)^P.d + P.η*(P.R*(y*k)-g k)^P.d ≤
      P.β*(1-P.δ)*P.V g k + (1-P.β+P.η)*P.flow g k := by
    unfold η at hi hu ⊢
    linarith only [hi, hu]
  have hfirst : (P.R*k-y*k)^P.d = (P.R-y)^P.d * k^P.d := by
    rw [← sub_mul, Real.mul_rpow (sub_nonneg.mpr hyR) hp.le]
  have hsecond : (P.R*(y*k)-g k)^P.d = (P.R*y-ratio g k)^P.d * k^P.d := by
    rw [← Real.mul_rpow (sub_nonneg.mpr hRy) hp.le, sub_mul, he, mul_assoc]
  have hflow : P.flow g k = (P.R-ratio g k)^P.d * k^P.d := by
    rw [← Real.mul_rpow (sub_nonneg.mpr hR) hp.le, sub_mul, he]
    rfl
  rw [hfirst, hsecond, hflow, ← e.feasible.scaled hk] at bound
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp P.d)
  linarith only [bound]

#print axioms Equilibrium.strict_benchmark
#print axioms Equilibrium.two_date_necessary

end GlobalStrictSaving.Market

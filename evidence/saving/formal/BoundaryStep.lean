import LowSaving

/-!
Propagation of a bound on the normalized current payoff. At the lower
state compare first with the higher state itself, then with its chosen
action. The first comparison implies feasibility of the second.
-/

noncomputable section
namespace GlobalStrictSaving.Market
namespace BoundaryStep

variable {P : Market} {g : ℝ → ℝ} {s p t k : ℝ}

/-- Weighted arithmetic and geometric means give the supporting line. -/
private lemma tangent (P : Market) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b^P.d ≤ a^P.d + P.d*a^(-P.γ)*(b-a) := by
  have he : P.d+P.γ = 1 := sub_add_cancel _ _
  have hm := Real.geom_mean_le_arith_mean2_weighted
    P.d_pos.le P.gamma_pos.le hb ha.le he
  have hd : a^P.d = a^(-P.γ)*a := by
    rw [show P.d = -P.γ+1 by linarith, Real.rpow_add ha, Real.rpow_one]
  calc
    _ = b^P.d*a^P.γ*a^(-P.γ) := by
      rw [mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (P.d*b+P.γ*a)*a^(-P.γ) :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_pos_of_pos ha _).le
    _ = _ := by rw [hd,show P.γ = 1-P.d by linarith]; ring

/-- Choosing t*k directly at k bounds its continuation payoff.
A normalized payoff increase then requires ample current consumption. -/
private lemma spare (e : P.Equilibrium g)
    (hk : P.a ≤ k) (hk0 : 0 < k) (hp : 0 < p)
    (ht : 1 < t) (htR : t < P.R)
    (hcost : (P.δ-P.η)*(P.R*(t-1)+t*p)^P.d < P.δ*s*t^P.d+(P.R-t)^P.d-s)
    (lo : P.W g k ≤ s*k^P.d) (hi : s*(t*k)^P.d < P.W g (t*k)) :
    t*p*k < P.R*k - g (t*k) := by
  have ht0 := zero_lt_one.trans ht
  have htk := hk.trans (le_mul_of_one_le_left hk0.le ht.le)
  have hdiff := sub_pos.mpr P.η_lt
  have hic := e.ic hk htk (mul_le_mul_of_nonneg_right htR.le hk0.le)
  rw [← sub_mul,Real.mul_rpow (sub_nonneg.mpr htR.le) hk0.le] at hic
  have hw : P.δ * P.W g (t*k) = P.η*P.V g (t*k) +
      (P.δ-P.η)*(P.R*(t*k)-g (t*k))^P.d := by
    rw [e.feasible.accounting htk]
    unfold η flow
    ring
  have hδ := mul_lt_mul_of_pos_left hi P.delta_pos
  rw [Real.mul_rpow ht0.le hk0.le, hw] at hδ
  have h₁ := mul_lt_mul_of_pos_right hcost (Real.rpow_pos_of_pos hk0 P.d)
  have ha := add_pos (mul_pos P.return_pos (sub_pos.mpr ht)) (mul_pos ht0 hp)
  have h₂ : ((P.R*(t-1)+t*p)*k)^P.d < (P.R*(t*k)-g (t*k))^P.d := by
    rw [Real.mul_rpow ha.le hk0.le]
    apply lt_of_mul_lt_mul_left _ hdiff.le
    linarith only [lo, hic, h₁, hδ]
  have hh := (Real.rpow_lt_rpow_iff (mul_pos ha hk0).le
    (sub_nonneg.mpr (e.feasible _ htk).2) P.d_pos).mp h₂
  linarith only [hh]


private lemma slope (P : Market) (hk0 : 0 < k) (hp : 0 < p) (ht0 : 0 < t)
    (hprice : P.R < s*p^P.γ) {c : ℝ} (hc : t*p*k < c) :
    P.R*c^(-P.γ) < s*(t*k)^(-P.γ) := by
  have htpk := mul_pos (mul_pos ht0 hp) hk0
  calc
    _ ≤ P.R*(t*p*k)^(-P.γ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos htpk hc.le (neg_nonpos.mpr P.gamma_pos.le))
      P.return_pos.le
    _ < s*p^P.γ*(t*p*k)^(-P.γ) :=
      mul_lt_mul_of_pos_right hprice (Real.rpow_pos_of_pos htpk _)
    _ = _ := by
      rw [show t*p*k = p*(t*k) by ring,Real.mul_rpow hp.le (mul_pos ht0 hk0).le,
          ← mul_assoc, mul_assoc s, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]

end BoundaryStep

/-- If the level satisfies the cost test and the marginal price test,
the normalized payoff bound also holds after multiplying wealth by t. -/
theorem level_step {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    {s p t k : ℝ} (hk : P.a ≤ k) (hk0 : 0 < k) (hs : 0 < s) (hp : 0 < p)
    (hprice : P.R < s*p^P.γ) (ht : 1 < t) (htR : t < P.R)
    (hcost : (P.δ-P.η)*(P.R*(t-1)+t*p)^P.d < P.δ*s*t^P.d+(P.R-t)^P.d-s)
    (low : P.w g k ≤ s) : P.w g (t*k) ≤ s := by
  by_contra! up
  have ht0 := zero_lt_one.trans ht
  have htk := hk.trans (le_mul_of_one_le_left hk0.le ht.le)
  have htk0 := mul_pos ht0 hk0
  have lo := (div_le_iff₀ (Real.rpow_pos_of_pos hk0 P.d)).mp low
  have hi := (lt_div_iff₀ (Real.rpow_pos_of_pos htk0 P.d)).mp up
  have hc := BoundaryStep.spare e hk hk0 hp ht htR hcost lo hi
  have hpos := (mul_pos (mul_pos ht0 hp) hk0).trans hc
  have hfeas := e.feasible _ htk
  have hic := e.ic hk hfeas.1 (sub_nonneg.mp hpos.le)
  have hu := BoundaryStep.tangent P hpos (sub_nonneg.mpr hfeas.2)
  have hl := mul_le_mul_of_nonneg_left (BoundaryStep.tangent P htk0 hk0.le) hs.le
  have hm := BoundaryStep.slope P hk0 hp ht0 hprice hc
  have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm P.d_pos)
    (mul_pos (sub_pos.mpr ht) hk0)
  unfold W flow at hi
  linarith only [lo,hi,hic,hu,hl,hh]

#print axioms level_step
end GlobalStrictSaving.Market

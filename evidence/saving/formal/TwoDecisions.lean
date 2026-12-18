import SavingTest

/-!
A uniform two-decision increase. We obtain a single strictly positive
factor by continuity. The explicit bound and the near-benchmark rate are
proved separately in the manuscript.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
variable {P : Market} {g : ℝ → ℝ}

namespace TwoDecisions

def target (P : Market) (t : ℝ) : ℝ :=
  (P.R-t)^P.d + P.bonus * t^P.d

def skipBound (P : Market) (r : ℝ) : ℝ :=
  P.B^P.d + P.η*(P.B*r)^P.d - P.δ*(P.R-r)^P.d

/-- Comparing with a fixed upward target gives a common payoff bound. -/
lemma lower (e : P.Equilibrium g) (hh : P.High) {k t : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (ht : 1 < t) (hrt : t < P.R) :
    target P t * k^P.d ≤ P.W g k := by
  have ht0 := zero_le_one.trans ht.le
  have htk := hk.trans (le_mul_of_one_le_left hp.le ht.le)
  have hsave := e.strict_saving hh htk (mul_pos (zero_lt_one.trans ht) hp)
  have hvi := e.value_if_save htk hsave.le
  have hi := e.ic hk htk (mul_le_mul_of_nonneg_right hrt.le hp.le)
  have h1 : (P.R*k-t*k)^P.d=(P.R-t)^P.d*k^P.d := by
    rw [← sub_mul,Real.mul_rpow (sub_nonneg.mpr hrt.le) hp.le]
  have h2 : P.η*P.hold (t*k) = P.bonus*t^P.d*k^P.d := by
    unfold bonus hold
    rw [Real.mul_rpow P.B_pos.le (mul_nonneg ht0 hp.le),Real.mul_rpow ht0 hp.le]
    ring
  unfold target
  rw [add_mul,← h1,← h2]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvi P.η_pos.le)) hi

/-- If the second balance is near the original one, skipping directly to
that balance gives an upper bound with the same continuation as the path. -/
lemma upper (e : P.Equilibrium g) (hh : P.High) {k r : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hr : 1 < r) (hrt : r < P.R)
    (hz : g (g k) ≤ r*k) :
    (1-P.δ)*P.W g k ≤ skipBound P r * k^P.d := by
  have hs := e.strict_saving hh hk hp
  have hg := (e.feasible k hk).1
  have hs' := e.strict_saving hh hg (hp.trans hs)
  have hfe := e.feasible (g k) hg
  have hskip := e.ic hk hfe.1 (hz.trans (mul_le_mul_of_nonneg_right hrt.le hp.le))
  have hw : P.W g k = P.flow g k + P.η*(P.flow g (g k)+P.δ*P.V g (g (g k))) := by
    rw [W,e.feasible.recursion hg]
  have hc : P.flow g k ≤ P.B^P.d*k^P.d := by
    rw [← Real.mul_rpow P.B_pos.le hp.le,← P.hold_eq]
    exact Real.rpow_le_rpow (sub_nonneg.mpr (e.feasible k hk).2)
      (sub_le_sub_left hs.le _) P.d_pos.le
  have hc' : P.flow g (g k) ≤ (P.B*r)^P.d*k^P.d := by
    rw [← Real.mul_rpow (mul_nonneg P.B_pos.le (zero_le_one.trans hr.le)) hp.le,
        mul_assoc]
    apply Real.rpow_le_rpow (sub_nonneg.mpr hfe.2) _ P.d_pos.le
    exact le_trans (by rw [← P.hold_eq];exact sub_le_sub_left hs'.le _)
      (mul_le_mul_of_nonneg_left (hs'.le.trans hz) P.B_pos.le)
  have hc'' : (P.R-r)^P.d*k^P.d ≤ (P.R*k-g (g k))^P.d := by
    rw [← Real.mul_rpow (sub_nonneg.mpr hrt.le) hp.le,sub_mul]
    exact Real.rpow_le_rpow (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hrt.le hp.le))
      (sub_le_sub_left hz _) P.d_pos.le
  have hA := mul_le_mul_of_nonneg_left hc' P.η_pos.le
  have hB := mul_le_mul_of_nonneg_left hskip P.delta_pos.le
  have hC := mul_le_mul_of_nonneg_left hc'' P.delta_pos.le
  unfold skipBound
  linarith only [hw,hc,hA,hB,hC]

lemma room (hh : P.High) : ∃ t r : ℝ, 1 < t ∧ t < P.R ∧ 1 < r ∧ r < P.R ∧
    skipBound P r < (1-P.δ) * target P t := by
  obtain ⟨t,ht,hr,gain⟩ := improvement hh
  have hgap := mul_lt_mul_of_pos_left (gain t ht le_rfl) P.gap
  have hb : (1-P.δ)*P.bonus = P.η*P.B^P.d := by
    unfold bonus
    field_simp [P.gap.ne']
  have h1 : skipBound P 1 < (1-P.δ)*target P t := by
    unfold skipBound target
    rw [mul_one]
    change P.B^P.d + P.η*P.B^P.d - P.δ*P.B^P.d < _
    linarith only [hb,hgap]
  have hpow := Real.continuous_rpow_const P.d_pos.le
  have cc : Continuous (skipBound P) :=
    (continuous_const.add (continuous_const.mul
      (hpow.comp (continuous_const.mul continuous_id)))).sub
      (continuous_const.mul (hpow.comp (continuous_const.sub continuous_id)))
  have ev : ∀ᶠ r in 𝓝 (1 : ℝ), skipBound P r < (1-P.δ)*target P t :=
    cc.continuousAt.eventually_lt continuousAt_const h1
  have e := eventually_nhdsWithin_of_eventually_nhds (s := Ioi 1)
    (ev.and (eventually_lt_nhds P.return_gt))
  obtain ⟨r,⟨a,b⟩,c⟩ := (e.and
    (show ∀ᶠ v in 𝓝[>] (1:ℝ), 1 < v from self_mem_nhdsWithin)).exists
  exact ⟨t,r,ht,hr,c,b,a⟩
end TwoDecisions

open TwoDecisions

/-- One growth factor for every stationary equilibrium and every wealth
floor at the same preference parameters and return. -/
theorem uniform_two_periods (hh : P.High) :
    ∃ r : ℝ, 1 < r ∧ ∀ Q : Market,
      Q.R=P.R → Q.β=P.β → Q.δ=P.δ → Q.γ=P.γ →
      ∀ g : ℝ → ℝ, Q.Equilibrium g →
        ∀ k : ℝ, Q.a ≤ k → 0 < k → r*k < g (g k) := by
  obtain ⟨t,r,ht,htr,hr,hrr,hgain⟩ := room hh
  refine ⟨r,hr,?_⟩
  intro Q a b c d g e k hk hp
  have high : Q.High := by simpa only [High,a,b,c] using hh
  have ht' : t < Q.R := a.symm ▸ htr
  have hr' : r < Q.R := a.symm ▸ hrr
  have hgain' : skipBound Q r < (1-Q.δ)*target Q t := by
    simpa only [skipBound,target,bonus,η,Market.d,B,a,b,c,d] using hgain
  by_contra! hz
  have hi := upper e high hk hp hr hr' hz
  have lo := mul_le_mul_of_nonneg_left (lower e high hk hp ht ht') Q.gap.le
  have con := mul_lt_mul_of_pos_right hgain' (Real.rpow_pos_of_pos hp Q.d)
  rw [mul_assoc (1-Q.δ)] at con
  exact con.not_ge (lo.trans hi)

#print axioms uniform_two_periods

end GlobalStrictSaving.Market

import HoldSpreadGap

/-!
Right propagation of a hold. Deviating at a hold to a nearby balance
bounds its continuation payoff. This gives a uniform spending margin,
even without any assumed continuity of the policy or its value.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market.HoldSpread

variable {P : Market} {g : ℝ → ℝ} {k x y t ρ : ℝ}

private lemma deferred_id (e : P.Equilibrium g) (hk : P.a ≤ k) :
    P.δ*P.W g k = P.η*P.V g k + (P.δ-P.η)*P.flow g k := by
  unfold W
  rw [e.feasible.recursion hk]
  ring

/-- All nearby chosen actions leave at least ρ to consume even at k. -/
lemma near_margin (e : P.Equilibrium g) (hk : P.a ≤ k) (hp : 0 < k) (hh : g k = k) :
    ∃ ρ z : ℝ, 0 < ρ ∧ k < z ∧ ∀ y ∈ Icc k z, ρ ≤ P.R*k - g y := by
  let ρ := P.B*k/2
  have hb := mul_pos P.B_pos hp
  have hr : 0 < ρ := half_pos hb
  have hsmall : ρ < P.B*k := half_lt_self hb
  have hgap := sub_pos.mpr P.η_lt
  have he : (P.δ-1)*P.W g k+(P.B*k)^P.d = (P.δ-P.η)*(P.B*k)^P.d := by
    have hi := deferred_id e hk
    have hw : P.W g k = (P.B*k)^P.d + P.η*P.V g k := by
      unfold W flow
      rw [hh,P.hold_eq]
    unfold flow at hi
    rw [hh,P.hold_eq] at hi
    linarith only [hi,hw]
  have pow := Real.continuous_rpow_const P.d_pos.le
  have l : Continuous (fun y : ℝ => (P.δ-P.η)*(ρ+P.R*(y-k))^P.d) :=
    continuous_const.mul (pow.comp (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))))
  have r : Continuous (fun y : ℝ => (P.δ-1)*P.W g k + (P.R*k-y)^P.d) :=
    continuous_const.add (pow.comp (continuous_const.sub continuous_id))
  have nk : k < P.R*k := by linarith only [hb,P.hold_eq k]
  have good : ∀ᶠ y in 𝓝[>] k, y < P.R*k ∧
      (P.δ-P.η)*(ρ+P.R*(y-k))^P.d < (P.δ-1)*P.W g k + (P.R*k-y)^P.d := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine (eventually_lt_nhds nk).and (l.continuousAt.eventually_lt r.continuousAt ?_)
    simp only [sub_self,mul_zero,add_zero,P.hold_eq,he]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr.le hsmall P.d_pos) hgap
  obtain ⟨z,hz,ok⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp good
  refine ⟨ρ,z,hr,hz,?_⟩
  intro y hy
  rcases hy.1.eq_or_lt with heq|hky
  · rw [← heq,hh,P.hold_eq]
    exact hsmall.le
  have hay := hk.trans hky.le
  obtain ⟨hfe,ht⟩ := ok (show y ∈ Ioc k z from ⟨hky,hy.2⟩)
  have hw : P.W g k ≤ P.W g y := by
    have gf := e.feasible k hk
    have hg := mul_le_mul_of_nonneg_left hky.le P.return_pos.le
    have hu := Real.rpow_le_rpow (sub_nonneg.mpr gf.2)
      (sub_le_sub_right hg (g k)) P.d_pos.le
    exact (add_le_add_left hu _).trans (e.ic hay gf.1 (gf.2.trans hg))
  have hc : (P.δ-1)*P.W g k + (P.R*k-y)^P.d ≤ (P.δ-P.η)*P.flow g y := by
    linarith only [deferred_id e hay, e.ic hk hay hfe.le,
      mul_le_mul_of_nonneg_left hw P.delta_pos.le]
  by_contra! hn
  have h := Real.rpow_le_rpow (sub_nonneg.mpr (e.feasible y hay).2)
    (show P.R*y-g y ≤ ρ+P.R*(y-k) by linarith only [hn]) P.d_pos.le
  exact (ht.trans_le hc).not_ge (mul_le_mul_of_nonneg_left h hgap.le)

/-- An upper estimate on a short increment, obtained by choosing the
richer self's action at the poorer state. -/
lemma upper_increment (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hx : P.a ≤ x) (hp : 0 < x) (hxy : x < y) (hyt : y ≤ t)
    (hr : 0 < ρ) (hmar : ρ ≤ P.R*x-g y) :
    ρ*excess P g y - ρ*excess P g x ≤
      P.R * (factor P * excess P g t) * (y-x) + P.R^2*slopeU P ρ*(y-x)^2 := by
  have hy := hx.trans hxy.le
  have hy0 := hp.trans hxy
  have hgy := not_below e eq hy hy0
  have hfe := e.feasible y hy
  have hstep := mul_pos P.return_pos (sub_pos.mpr hxy)
  have h₁ := tangent P (hr.trans_le hmar) (sub_nonneg.mpr hfe.2)
  have h₂ := e.ic hx hfe.1 (sub_nonneg.mp (hr.le.trans hmar))
  have h₃ := lower_base eq hp hy0
  have h₄ : slopeU P (P.B*y)*(g y-y) ≤ factor P * excess P g t := by
    have h := tangent P (mul_pos P.B_pos hy0) (sub_nonneg.mpr hfe.2)
    refine le_trans ?_ ((consumption_cost e hy).trans
      (mul_le_mul_of_nonneg_left (monotone_excess e eq hy hy0 hyt) (factor_pos P).le))
    unfold flow
    rw [show P.R*y-g y-P.B*y = y-g y by unfold B;ring] at h
    linarith only [h]
  have hab : P.R*x - g y ≤ P.B*y := by
    rw [← P.hold_eq]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hxy.le P.return_pos.le) hgy
  have h₅ : ρ*(slopeU P (P.R*x-g y)-slopeU P (P.B*y)) ≤
      factor P * excess P g t + slopeU P ρ*(P.R*(y-x)) := by
    refine (variation P hr hmar hab).trans ?_
    rw [show P.B*y-(P.R*x-g y) = (g y-y)+P.R*(y-x) by unfold B;ring, mul_add]
    exact add_le_add h₄ (mul_le_mul_of_nonneg_right (decreasing P hr (hmar.trans hab)) hstep.le)
  have inc : P.W g y - P.W g x ≤ slopeU P (P.R*x-g y)*(P.R*(y-x)) := by
    change (P.R*y-g y)^P.d + P.η*P.V g (g y) - P.W g x ≤ _
    linarith only [h₁,h₂]
  unfold excess at h₅ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₅ hstep.le,
    mul_le_mul_of_nonneg_left inc hr.le,mul_le_mul_of_nonneg_left h₃ hr.le]

lemma extend_hold (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hk : P.a ≤ k) (hp : 0 < k) (hh : g k = k) :
    ∃ z : ℝ, k < z ∧ ∀ y ∈ Icc k z, g y = y := by
  obtain ⟨ρ,z,hr,hz,hm⟩ := near_margin e hk hp hh
  have hden := mul_pos P.return_pos (factor_pos P)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos hr hden)
  refine ⟨min z (k+ε),lt_min hz (lt_add_of_pos_right _ hε),?_⟩
  intro y hy
  have small : P.R*factor P*(y-k) < ρ := by
    have h' := (hy.2.trans (min_le_right _ _))
    rw [mul_comm]
    exact (lt_div_iff₀ hden).mp ((show y-k ≤ ε by linarith only [h']).trans_lt hε')
  have he := subdivide (fun x => ρ * excess P g x)
    (L:=P.R*(factor P * excess P g y)) (C:=P.R^2*slopeU P ρ) hy.1 (by
      intro u v hu huv hv
      have hvz := hv.trans (hy.2.trans (min_le_left _ _))
      have hmar := (hm v ⟨hu.trans huv.le,hvz⟩).trans
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hu P.return_pos.le) (g v))
      exact upper_increment e eq (hk.trans hu) (hp.trans_le hu) huv hv hr hmar)
  rw [hold_zero e hk hh,mul_zero,sub_zero] at he
  apply zero_hold e eq (hk.trans hy.1) (hp.trans_le hy.1)
  by_contra! h
  linarith only [he,mul_lt_mul_of_pos_right small h]

end GlobalStrictSaving.Market.HoldSpread

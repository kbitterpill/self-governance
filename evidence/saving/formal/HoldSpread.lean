import BoundarySaving
import HoldSpreadLocal

/-!
If a pure rule ever holds at positive wealth at the benchmark, it must
hold at every positive balance. In particular a stationary equilibrium
saving anywhere at equality must save strictly everywhere above zero.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace HoldSpread

/-- A finite upper endpoint of holding balances must also hold.
Otherwise nearly adjacent smaller balances would prefer to jump to it. -/
private lemma endpoint {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    (eq : P.η*P.B = 1-P.δ) {S : Set ℝ} (hs : S.Nonempty) (hb : BddAbove S)
    (hon : ∀ z ∈ S, P.a ≤ z ∧ 0 < z ∧ g z = z)
    (ha : P.a ≤ sSup S) (hp : 0 < sSup S) : g (sSup S) = sSup S := by
  let t := sSup S
  have hv : P.V g t ≤ P.hold t := by
    by_contra! h
    have hgt : P.holdNow t < (P.R*t-t)^P.d + P.η*P.V g t := by
      rw [P.hold_eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_left h P.η_pos) _
    have hrt : t < P.R*t := by
      linarith only [P.hold_eq t,show 0 < P.B*t from mul_pos P.B_pos hp]
    have right : Continuous (fun z => P.R*z) := continuous_const.mul continuous_id
    have action : Continuous (fun z => (P.R*z-t)^P.d + P.η*P.V g t) :=
      ((Real.continuous_rpow_const P.d_pos.le).comp (right.sub continuous_const)).add
        continuous_const
    have good : ∀ᶠ z in 𝓝[<] t,
        t < P.R*z ∧ P.holdNow t < (P.R*z-t)^P.d + P.η*P.V g t := by
      apply eventually_nhdsWithin_of_eventually_nhds
      exact (continuousAt_const.eventually_lt right.continuousAt hrt).and
        (continuousAt_const.eventually_lt action.continuousAt hgt)
    obtain ⟨l,hl,hl'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp good
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hs hl
    obtain ⟨haz,hpz,hold⟩ := hon z hz
    have hzt : z ≤ t := le_csSup hb hz
    rcases hzt.eq_or_lt with he|hlt
    · rw [he] at haz hold
      exact h.not_ge (hold_value_id e haz hold).le
    obtain ⟨hfe,hlo⟩ := hl' (show z ∈ Ico l t from ⟨hz'.le,hlt⟩)
    have hdev := e.ic haz ha hfe.le
    rw [hold_payoff e haz hold] at hdev
    have hlt' : P.holdNow z ≤ P.holdNow t := sub_nonneg.mp
      ((mul_pos (mul_pos (positive P (mul_pos P.B_pos hp)) P.return_pos)
        (sub_pos.mpr hlt)).le.trans (lower_base eq hpz hp))
    exact hlo.not_ge (hdev.trans hlt')
  have hg := not_below e eq ha hp
  have hc : P.flow g t ≤ (P.B*t)^P.d := by
    apply Real.rpow_le_rpow (sub_nonneg.mpr (e.feasible _ ha).2) _ P.d_pos.le
    rw [← P.hold_eq]
    exact sub_le_sub_left hg _
  apply zero_hold e eq ha hp
  apply sub_nonpos.mpr
  change P.W g t ≤ P.holdNow t
  rw [e.feasible.accounting ha]
  unfold holdNow
  have hbar : P.β * P.hold t + (1-P.β) * (P.B*t)^P.d =
      (P.B*t)^P.d + P.η * P.hold t := by
    unfold η
    linarith only [congrArg (fun r => P.β*r) (P.hold_id t)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv P.beta_pos.le)
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr P.beta_lt.le))).trans hbar.le

end HoldSpread

open HoldSpread

theorem hold_spreads {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    (eq : P.η*P.B = 1-P.δ) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) (hh : g k = k) :
    ∀ y : ℝ, P.a ≤ y → 0 < y → g y = y := by
  intro y hy hy0
  rcases le_total y k with hyk|hky
  · exact zero_hold e eq hy hy0 ((monotone_excess e eq hy hy0 hyk).trans (hold_zero e hk hh).le)
  let S := {z : ℝ | z ∈ Icc k y ∧ g z = z}
  have hmk : k ∈ S := ⟨⟨le_rfl,hky⟩,hh⟩
  have hs : S.Nonempty := ⟨k,hmk⟩
  have hby : y ∈ upperBounds S := fun _ h => h.1.2
  have hb : BddAbove S := ⟨y,hby⟩
  let t := sSup S
  have hkt : k ≤ t := le_csSup hb hmk
  have hty : t ≤ y := csSup_le hs hby
  have ha := hk.trans hkt
  have ht := hp.trans_le hkt
  have hgt : g t = t :=
    endpoint e eq hs hb (fun _ h => ⟨hk.trans h.1.1,hp.trans_le h.1.1,h.2⟩) ha ht
  rcases hty.eq_or_lt with he|hlt
  · rwa [← he]
  obtain ⟨z,hz,hblock⟩ := extend_hold e eq ha ht hgt
  have hm := lt_min hz hlt
  have hmem : min z y ∈ S :=
    ⟨⟨hkt.trans hm.le,min_le_right _ _⟩,hblock _ ⟨hm.le,min_le_left _ _⟩⟩
  exact (hm.not_ge (le_csSup hb hmem)).elim

#print axioms hold_spreads
end GlobalStrictSaving.Market

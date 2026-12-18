import DrawData

/-!
The value and payoff at the upper end of a restricted segment. Only
the continuation is extended provisionally, by its supremum. The actual
new continuation will come from the selected action at each new state.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Baseline
variable {P : Market} {g V : ℝ → ℝ} {t : ℝ}

def past (P : Market) (g V : ℝ → ℝ) (t : ℝ) :=
  sSup ((fun k => P.score V k (g k)) '' Ico P.a t)

def freeze (P : Market) (V : ℝ → ℝ) (t y : ℝ) :=
  if y < t then V y else sSup (V '' Ico P.a t)

lemma old_value (P : Market) (V : ℝ → ℝ) {y : ℝ} (hy : y < t) :
    freeze P V t y = V y := if_pos hy

lemma nn (P : Market) (t k : ℝ) (h : k ∈ Ico P.a t) : 0 ≤ k := P.floor_nonneg.trans h.1

lemma value_cap (h : P.Draw (Ico P.a t) g V) : BddAbove (V '' Ico P.a t) := by
  refine ⟨P.ceiling*t^P.d,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact (h.bound _ hk).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (nn _ _ _ hk) hk.2.le P.d_pos.le) P.ceiling_pos.le)

lemma pay_cap (h : P.Draw (Ico P.a t) g V) :
    BddAbove ((fun k => P.score V k (g k)) '' Ico P.a t) := by
  obtain ⟨M,hM⟩ := value_cap h
  refine ⟨M,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  change P.score V k (g k) ≤ M
  apply le_trans _ (hM (show V k ∈ V '' Ico P.a t from ⟨k,hk,rfl⟩))
  conv_rhs => rw [h.recu _ hk]
  exact add_le_add_right (mul_le_mul_of_nonneg_right P.η_lt.le (h.bound _ (h.inside _ hk)).1) _

lemma below_past (h : P.Draw (Ico P.a t) g V) {k : ℝ} (hk : k ∈ Ico P.a t) :
    P.score V k (g k) ≤ past P g V t :=
  le_csSup (pay_cap h) ⟨k,hk,rfl⟩

lemma from_below (ht : P.a < t) : ∀ᶠ z in 𝓝[<] t, z ∈ Ico P.a t := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds ht)] with x hx h
  exact ⟨h.le,hx⟩

lemma hold_cont (P : Market) : Continuous P.holdNow := by
  have hu : Continuous (fun u : ℝ => (P.B*u)^P.d) :=
    (Real.continuous_rpow_const P.d_pos.le).comp (continuous_const.mul continuous_id)
  exact hu.add (continuous_const.mul (hu.div_const _))

lemma past_bound (h : P.Draw (Ico P.a t) g V) (ht : P.a < t) :
    P.holdNow t ≤ past P g V t :=
  le_of_tendsto ((hold_cont P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((from_below ht).mono fun _ hk => (h.benchmark _ hk).trans (below_past h hk))

lemma fixed_alternative (h : P.Draw (Ico P.a t) g V) {y : ℝ} (hy : y ∈ Ico P.a t) :
    P.score V t y ≤ past P g V t := by
  have hc : Continuous (fun u : ℝ => P.score V u y) :=
    ((Real.continuous_rpow_const P.d_pos.le).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
  have lim : Tendsto (fun u : ℝ => P.score V u y) (𝓝[<] t) (𝓝 (P.score V t y)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto lim
  filter_upwards [from_below (hy.1.trans_lt hy.2),eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hy.2)] with k hk hyk
  exact (h.optimal k hk y hy hyk.le).trans (below_past h hk)

lemma frozen_mono (h : P.Draw (Ico P.a t) g V) : MonotoneOn (freeze P V t) (Ici P.a) := by
  intro y hy z hz hyz
  unfold freeze
  split
  next hyt =>
    split
    next hzt => exact h.val_mono (nn P t) ⟨hy,hyt⟩ ⟨hz,hzt⟩ hyz
    next => exact le_csSup (value_cap h) ⟨y,⟨hy,hyt⟩,rfl⟩
  next hyt => rw [if_neg (fun hzt => hyt (hyz.trans_lt hzt))]

lemma frozen_right (h : P.Draw (Ico P.a t) g V) :
    ∀ y ∈ Ici P.a, Tendsto (freeze P V t) (𝓝[>] y) (𝓝 (freeze P V t y)) := by
  intro y hy
  by_cases hyt : y < t
  · rw [old_value P V hyt]
    refine (h.right y ⟨hy,hyt⟩).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hyt)] with z hz
    exact (old_value P V hz).symm
  unfold freeze
  rw [if_neg hyt]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (if_neg (fun hzt => hyt (lt_trans hz hzt))).symm


lemma frozen_price (h : P.Draw (Ico P.a t) g V) (ht : P.a < t) {y : ℝ} (hy : t ≤ y) :
    P.η*freeze P V t y ≤ P.δ*past P g V t - (P.δ-P.η)*(P.B*t)^P.d := by
  rw [freeze,if_neg hy.not_gt]
  apply (le_div_iff₀' P.η_pos).mp
  apply csSup_le ((nonempty_Ico.mpr ht).image _)
  rintro _ ⟨z,hz,rfl⟩
  apply (le_div_iff₀' P.η_pos).mpr
  have r : Continuous (fun v : ℝ => P.δ*past P g V t - (P.δ-P.η)*(P.B*v)^P.d) :=
    continuous_const.sub (continuous_const.mul ((Real.continuous_rpow_const P.d_pos.le).comp
      (continuous_const.mul continuous_id)))
  have lim := (r.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
  apply ge_of_tendsto lim
  filter_upwards [from_below ht,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hz.2)] with v hv hgt
  have lower := h.val_mono (nn P t) hz hv hgt.le
  have flow := Real.rpow_le_rpow (mul_nonneg P.B_pos.le (nn P t v hv))
    (show P.B*v ≤ P.R*v-g v by rw [← P.hold_eq]; exact sub_le_sub_left (h.down _ hv) _) P.d_pos.le
  linarith only [h.account hv,mul_le_mul_of_nonneg_left (below_past h hv) P.delta_pos.le,
    mul_le_mul_of_nonneg_left flow (sub_nonneg.mpr P.η_lt.le),
    mul_le_mul_of_nonneg_left lower P.η_pos.le]

lemma past_winner (h : P.Draw (Ico P.a t) g V) (ht : P.a < t)
    {k y : ℝ} (hk : t ≤ k) (ho : P.Opt (Ici P.a) (freeze P V t) k y) :
    past P g V t ≤ P.score (freeze P V t) k y := by
  apply csSup_le ((nonempty_Ico.mpr ht).image _)
  rintro _ ⟨z,hz,rfl⟩
  have ha := h.inside z hz
  have hz' := (h.down z hz).trans (hz.2.le.trans hk)
  have hr := hz'.trans (le_mul_of_one_le_left (P.floor_nonneg.trans (ha.1.trans hz')) P.return_gt.le)
  change P.score V z (g z) ≤ P.score (freeze P V t) k y
  apply le_trans _ (ho.win (g z) ha.1 hr)
  rw [score,score,old_value P V ha.2]
  have hcost := (h.down z hz).trans (le_mul_of_one_le_left (nn _ _ _ hz) P.return_gt.le)
  exact add_le_add_left (Real.rpow_le_rpow (sub_nonneg.mpr hcost)
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (hz.2.le.trans hk) P.return_pos.le) _)
    P.d_pos.le) _

end Baseline
end GlobalStrictSaving.Market

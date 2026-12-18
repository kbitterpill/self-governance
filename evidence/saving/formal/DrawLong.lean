import DrawAdd
import DrawSeed

/-!
Exactly two situations occur at the end of a segment. With equality
we can restart at the holding boundary. Otherwise we freeze the old
values and use the resulting choices for a short additional interval.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Baseline
variable {P : Market} {g V : ℝ → ℝ} {t : ℝ}

lemma restart (h : P.Draw (Ico P.a t) g V) (ht : P.a < t)
    (eq : past P g V t = P.holdNow t) (low : P.η*P.B < 1-P.δ) :
    ∃ u : ℝ, t < u ∧ ∃ f U, Extra P t u V f U := by
  have hp := P.floor_nonneg.trans_lt ht
  obtain ⟨u,htu,seed⟩ := draw_seed low hp
  let f := fun _ : ℝ => t
  let Z := fun k : ℝ => (P.R*k-t)^P.d+P.δ*P.hold t
  change P.Draw (Ico t u) f Z at seed
  have hs (k : ℝ) (hk : t ≤ k) : splice t V Z k = Z k := if_neg hk.not_gt
  have gt : Z t = P.hold t := by
    unfold Z
    rw [P.hold_eq]
    linarith only [P.hold_id t]
  have hv (k y : ℝ) (hy : t ≤ y) : P.score (splice t V Z) k y = P.score Z k y := by
    rw [score,score,hs y hy]
  refine ⟨u,htu,f,Z,fun _ hk => ⟨ht.le,hk.1⟩,?_,?_,?_,seed.bound,seed.right⟩
  · intro k hk
    change Z k = (P.R*k-t)^P.d+P.δ*splice t V Z t
    rw [hs t le_rfl]
    exact seed.recu k hk
  · intro k hk y hy
    change P.score (splice t V Z) k y ≤ P.score (splice t V Z) k t
    rw [hv _ t le_rfl]
    rcases le_or_gt t y with hty|hyt
    · rw [hv _ y hty]
      exact seed.optimal k hk y ⟨hty,hy.2.trans_lt hk.2⟩ hy.2
    have hyl := fixed_alternative h (show y ∈ Ico P.a t from ⟨hy.1,hyt⟩)
    have hh : P.score (splice t V Z) t y ≤ P.score (splice t V Z) t t := by
      rw [hv _ t le_rfl,score,splice,if_pos hyt,score,gt,P.hold_eq]
      exact hyl.trans_eq eq
    rw [← hv _ t le_rfl]
    rcases hk.1.eq_or_lt with he|he
    · rwa [← he]
    exact (Extension.strict_up P _ he hyt
      (le_mul_of_one_le_left hp.le P.return_gt.le) hh).le
  · intro k hk
    change _ ≤ P.score (splice t V Z) k t
    rw [hv _ t le_rfl]
    exact seed.benchmark _ hk

private lemma room (h : P.holdNow t < past P g V t) :
    ∃ u : ℝ, t < u ∧ ∀ k ∈ Ico t u, P.holdNow k < past P g V t ∧
      (P.R*k-t)^P.d - (P.δ-P.η)*(P.B*t)^P.d < (1-P.δ)*past P g V t := by
  let A := fun k : ℝ => (P.R*k-t)^P.d - (P.δ-P.η)*(P.B*t)^P.d
  have hc : Continuous A := ((Real.continuous_rpow_const P.d_pos.le).comp
    ((continuous_const.mul continuous_id).sub continuous_const)).sub continuous_const
  have hi : A t < (1-P.δ)*past P g V t := by
    unfold A
    rw [P.hold_eq]
    unfold holdNow at h
    linarith only [mul_lt_mul_of_pos_left h P.gap,congrArg (fun z => P.η*z) (P.hold_id t)]
  have near : ∀ᶠ k in 𝓝 t, P.holdNow k < past P g V t ∧ A k < (1-P.δ)*past P g V t :=
    (((hold_cont P).tendsto t).eventually (gt_mem_nhds h)).and
      ((hc.tendsto t).eventually (gt_mem_nhds hi))
  obtain ⟨l,u,ht,good⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  exact ⟨u,ht.2,fun _ hk => good ⟨ht.1.trans_le hk.1,hk.2⟩⟩


lemma strict (h : P.Draw (Ico P.a t) g V) (ht : P.a < t)
    (gap : P.holdNow t < past P g V t) :
    ∃ u : ℝ, t < u ∧ ∃ f U, Extra P t u V f U := by
  obtain ⟨u,hu,small⟩ := room gap
  let Z := freeze P V t
  obtain ⟨f,hf,hr⟩ := Extension.select P (frozen_mono h) (frozen_right h)
  let U := Extension.returned P Z f
  let W := fun k => P.score Z k (f k)
  have feasible (k : ℝ) (hk : t ≤ k) : P.a ≤ P.R*k :=
    (ht.le.trans hk).trans (P.keep_feasible (ht.le.trans hk))
  have opt (k : ℝ) (hk : t ≤ k) : P.Opt (Ici P.a) Z k (f k) :=
    hf k (feasible k hk)
  have level (k : ℝ) (hk : t ≤ k) : past P g V t ≤ W k := past_winner h ht hk (opt k hk)
  have before (k : ℝ) (hk : k ∈ Ico t u) : f k < t := by
    by_contra! hle
    have top := Real.rpow_le_rpow (sub_nonneg.mpr (opt k hk.1).cost)
      (sub_le_sub_left hle (P.R*k)) P.d_pos.le
    have price := frozen_price h ht hle
    have lower := level k hk.1
    unfold W Z score at lower
    linarith only [top,price,lower,(small k hk).2]
  have old (k y : ℝ) (hy : y < t) :
      P.score (splice t V U) k y = P.score Z k y := by
    rw [score,score,splice,if_pos hy,show Z y=V y from old_value P V hy]
  have budget (k : ℝ) (hk : k ∈ Ico t u) : f k ∈ Icc P.a k :=
    ⟨(opt k hk.1).mem,(before _ hk).le.trans hk.1⟩
  refine ⟨u,hu,f,U,budget,?_,?_,?_,?_,fun k hk => hr _ (feasible _ hk.1)⟩
  · intro k hk
    rw [splice,if_pos (before _ hk)]
    unfold U Extension.returned Z
    rw [old_value P V (before _ hk)]
  · intro k hk y hy
    rw [old k _ (before _ hk)]
    have cost := hy.2.trans (P.keep_feasible (ht.le.trans hk.1))
    rcases lt_or_ge y t with he|he
    · rw [old _ _ he]
      exact (opt _ hk.1).win _ hy.1 cost
    have hy' : y ∈ Ico t u := ⟨he,hy.2.trans_lt hk.2⟩
    have hW : W y ≤ W k := Extension.payoff_order (opt y he) (opt k hk.1) hy.2
    have account : P.η * U y = P.δ * W y - (P.δ-P.η)*(P.R*y-f y)^P.d := by
      unfold U Extension.returned W score;ring
    have hcost : P.B*t ≤ P.R*y-f y := by
      have hlin := mul_le_mul_of_nonneg_left he P.B_pos.le
      rw [←P.hold_eq y] at hlin
      exact hlin.trans (sub_le_sub_left (budget _ hy').2 _)
    have hp := Real.rpow_le_rpow (mul_nonneg P.B_pos.le
      (P.floor_nonneg.trans ht.le)) hcost P.d_pos.le
    have flow := Real.rpow_le_rpow (sub_nonneg.mpr cost)
      (sub_le_sub_left he (P.R*k)) P.d_pos.le
    have inc := (small k hk).2.trans_le (mul_le_mul_of_nonneg_left
      (level k hk.1) P.gap.le)
    rw [score,splice,if_neg he.not_gt]
    change _ ≤ W k
    linarith only [inc,account,flow,mul_le_mul_of_nonneg_left hW P.delta_pos.le,
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr P.η_lt.le)]
  · intro k hk
    rw [old k _ (before _ hk)]
    exact (small k hk).1.le.trans (level k hk.1)
  · intro k hk
    have hb := budget k hk
    have hp := P.floor_nonneg.trans hb.1
    have hold : Z (f k) = V (f k) := old_value P V (before _ hk)
    unfold U Extension.returned
    rw [hold]
    exact Extension.initial_cap P (hp.trans hb.2) hp (opt _ hk.1).cost
      (h.bound _ ⟨hb.1,before _ hk⟩)

theorem prolong (h : P.Draw (Ico P.a t) g V) (ht : P.a < t) (low : P.η*P.B < 1-P.δ) :
    ∃ u : ℝ, t < u ∧ ∃ j Z : ℝ → ℝ, P.Draw (Ico P.a u) j Z ∧
      EqOn j g (Ico P.a t) ∧ EqOn Z V (Ico P.a t) := by
  have exists_extra : ∃ u : ℝ, t < u ∧ ∃ f U, Extra P t u V f U := by
    rcases (past_bound h ht).eq_or_lt with he|hs
    · exact restart h ht he.symm low
    exact strict h ht hs
  obtain ⟨u,hu,f,U,E⟩ := exists_extra
  exact ⟨u,hu,_,_,join h E,fun _ hk => if_pos hk.2,fun _ hk => if_pos hk.2⟩

#print axioms prolong
end Baseline
end GlobalStrictSaving.Market

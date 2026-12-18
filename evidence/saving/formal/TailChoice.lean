import TailData
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
Ordered optimal actions and their right limits. To preserve the old rule
when adding lower states, only the choices on the new interval use the
largest maximizer. The incumbent at the boundary may choose a smaller tie.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

structure Opt (P : Market) (D : Set ℝ) (V : ℝ → ℝ) (k y : ℝ) : Prop where
  mem : y ∈ D
  cost : y ≤ P.R*k
  win : ∀ z ∈ D, z ≤ P.R*k → P.score V k z ≤ P.score V k y

namespace Extension
variable {P : Market} {D : Set ℝ} {g V : ℝ → ℝ} {k t y z b : ℝ}

/-- A larger affordable action weakly preferred at k is strictly better
at any richer state. Center the continuation so that the two actions
are tied for the auxiliary comparison. -/
lemma strict_up (P : Market) (V : ℝ → ℝ) (hkt : k < t)
    (hyz : y < z) (hcost : z ≤ P.R*k) (h : P.score V k y ≤ P.score V k z) :
    P.score V t y < P.score V t z := by
  let F := fun u : ℝ => -((P.R*k-u)^P.d) / P.η
  have id (u : ℝ) : P.η*F u = -((P.R*k-u)^P.d) := mul_div_cancel₀ _ P.η_pos.ne'
  have he := P.strict_switch F hyz hcost hkt
    (by rw [id,id];ring)
  rw [id,id] at he
  unfold score at h ⊢
  linarith only [he,h]

lemma ordered (hk : P.Opt D V k y) (ht : P.Opt D V t z) (hkt : k < t) : y ≤ z := by
  by_contra! h
  have hl := hk.win z ht.mem (h.le.trans hk.cost)
  have hr := ht.win y hk.mem (hk.cost.trans (mul_le_mul_of_nonneg_left hkt.le P.return_pos.le))
  exact (strict_up P V hkt h hk.cost hl).not_ge hr

lemma payoff_order (hk : P.Opt D V k y) (ht : P.Opt D V t z) (hkt : k ≤ t) :
    P.score V k y ≤ P.score V t z := by
  have hu := mul_le_mul_of_nonneg_left hkt P.return_pos.le
  apply le_trans _ (ht.win y hk.mem (hk.cost.trans hu))
  exact add_le_add_left (Real.rpow_le_rpow (sub_nonneg.mpr hk.cost) (sub_le_sub_right hu _)
    P.d_pos.le) _

lemma value_order (hk : P.Opt D V k y) (ht : P.Opt D V t z) (hkt : k < t) :
    (P.R*k-y)^P.d+P.δ*V y ≤ (P.R*t-z)^P.d+P.δ*V z := by
  have ho := ordered hk ht hkt
  have hu := mul_le_mul_of_nonneg_left hkt.le P.return_pos.le
  have hr := ht.win y hk.mem (hk.cost.trans hu)
  have hcomp := Real.rpow_le_rpow (sub_nonneg.mpr ht.cost) (sub_le_sub_left ho (P.R*t)) P.d_pos.le
  have hcost := Real.rpow_le_rpow (sub_nonneg.mpr hk.cost) (sub_le_sub_right hu y) P.d_pos.le
  unfold score at hr
  have hv : V y ≤ V z := by
    apply le_of_mul_le_mul_left _ P.η_pos
    linarith only [hr,hcomp]
  linarith only [hr,hcost,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr P.η_lt.le)]

lemma value_mono (h : P.TailLaw D g V)
    (up : ∀ k ∈ D, ∀ t : ℝ, k < t → t ∈ D) : MonotoneOn V D := by
  intro k hk t ht hkt
  rcases hkt.eq_or_lt with rfl|hlt
  · exact le_rfl
  have opt (u : ℝ) (hu : u ∈ D) : P.Opt D V u (g u) :=
    ⟨up _ hu _ (h.rise _ hu),h.budget _ hu,h.optimal _ hu⟩
  rw [h.recu _ hk,h.recu _ ht]
  exact value_order (opt _ hk) (opt _ ht) hlt

lemma continuous_right {f : ℝ → ℝ} (h : Tendsto f (𝓝[>] y) (𝓝 (f y))) :
    ContinuousWithinAt f (Ici y) y := by
  have eq : Ici y = insert y (Ioi y) := by
    ext z
    simp only [mem_Ici,mem_insert_iff,mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [eq,continuousWithinAt_insert_self]
  exact h

/-- Continuity from above suffices for the limit of an ordered family of
optimal actions to be optimal against every action available at the limit. -/
lemma best_limit (right : ∀ z ∈ Ici b, Tendsto V (𝓝[>] z) (𝓝 (V z)))
    (opt : ∀ t > k, P.Opt (Ici b) V t (g t)) :
    ∃ y : ℝ, Tendsto g (𝓝[>] k) (𝓝 y) ∧
      Tendsto (fun t => V (g t)) (𝓝[>] k) (𝓝 (V y)) ∧
      P.Opt (Ici b) V k y ∧ ∀ z, P.Opt (Ici b) V k z → z ≤ y := by
  have mono : MonotoneOn g (Ioi k) := by
    intro u hu v hv h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact ordered (opt _ hu) (opt _ hv) h
  have hbd : BddBelow (g '' Ioi k) := by
    refine ⟨b,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (opt t ht).mem
  let y := sInf (g '' Ioi k)
  have hg : Tendsto g (𝓝[>] k) (𝓝 y) := mono.tendsto_nhdsGT hbd
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] k) (𝓝 k) := tendsto_id.mono_left nhdsWithin_le_nhds
  have gt : ∀ᶠ t in 𝓝[>] k, k < t := self_mem_nhdsWithin
  have hb : b ≤ y := ge_of_tendsto hg (gt.mono fun t h => (opt t h).mem)
  have hc : y ≤ P.R*k := le_of_tendsto_of_tendsto hg (ht.const_mul _)
    (gt.mono fun t h => (opt t h).cost)
  have hy : Tendsto g (𝓝[>] k) (𝓝[≥] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg,gt.mono (fun t h => ?_)⟩
    exact csInf_le hbd ⟨t,h,rfl⟩
  have hv : Tendsto (fun t => V (g t)) (𝓝[>] k) (𝓝 (V y)) :=
    (continuous_right (right y hb)).tendsto.comp hy
  refine ⟨y,hg,hv,⟨hb,hc,?_⟩,?_⟩
  · intro z hz hz'
    have lo : Tendsto (fun t => P.score V t z) (𝓝[>] k) (𝓝 (P.score V k z)) :=
      (((ht.const_mul P.R).sub_const z).rpow_const (Or.inr P.d_pos.le)).add_const _
    have hi : Tendsto (fun t => P.score V t (g t)) (𝓝[>] k) (𝓝 (P.score V k y)) :=
      (((ht.const_mul P.R).sub hg).rpow_const (Or.inr P.d_pos.le)).add (hv.const_mul _)
    apply le_of_tendsto_of_tendsto lo hi
    exact gt.mono (fun t h => (opt _ h).win _ hz
      (hz'.trans (mul_le_mul_of_nonneg_left h.le P.return_pos.le)))
  · intro z hz
    exact ge_of_tendsto hg (gt.mono fun t h => ordered hz (opt t h) h)

/-- A nondecreasing function continuous from above is upper semicontinuous. -/
lemma right_usc {f : ℝ → ℝ} (h : MonotoneOn f (Ici b))
    (right : ∀ y ∈ Ici b, Tendsto f (𝓝[>] y) (𝓝 (f y))) :
    UpperSemicontinuousOn f (Ici b) := by
  intro y hy z hz
  have gt : ∀ᶠ t in 𝓝[>] y, y < t := self_mem_nhdsWithin
  obtain ⟨u,hu,ht⟩ := (gt.and ((tendsto_order.mp (right _ hy)).2 z hz)).exists
  have hb : b ≤ u := le_trans hy hu.le
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)] with v hv hlt
  exact (h hv hb hlt.le).trans_lt ht

lemma opt_exists (P : Market) (mono : MonotoneOn V (Ici b))
    (right : ∀ y ∈ Ici b, Tendsto V (𝓝[>] y) (𝓝 (V y))) (hk : b ≤ P.R*k) :
    ∃ y : ℝ, P.Opt (Ici b) V k y := by
  have hv : UpperSemicontinuousOn (fun y => P.η*V y) (Ici b) := by
    apply right_usc
    · exact fun _ hu _ hv hle => mul_le_mul_of_nonneg_left (mono hu hv hle) P.η_pos.le
    · exact fun _ hy => (right _ hy).const_mul _
  have hc : Continuous (fun y : ℝ => (P.R*k-y)^P.d) :=
    (Real.continuous_rpow_const P.d_pos.le).comp (continuous_const.sub continuous_id)
  have usc : UpperSemicontinuousOn (P.score V k) (Icc b (P.R*k)) :=
    hc.continuousOn.upperSemicontinuousOn.add (hv.mono Icc_subset_Ici_self)
  obtain ⟨y,hy,hm⟩ := usc.exists_isMaxOn (nonempty_Icc.mpr hk) isCompact_Icc
  exact ⟨y,hy.1,hy.2,fun _ ha hc => hm ⟨ha,hc⟩⟩

def returned (P : Market) (V f : ℝ → ℝ) (k : ℝ) :=
  (P.R*k-f k)^P.d+P.δ*V (f k)

/-- A right-continuous selection on the new interval. Two uses of the
limit lemma avoid any continuity assumption on the original optimizer. -/
lemma select (P : Market) (mono : MonotoneOn V (Ici b))
    (right : ∀ y ∈ Ici b, Tendsto V (𝓝[>] y) (𝓝 (V y))) :
    ∃ f : ℝ → ℝ, (∀ k, b ≤ P.R*k → P.Opt (Ici b) V k (f k)) ∧
      ∀ k, b ≤ P.R*k → Tendsto (returned P V f) (𝓝[>] k) (𝓝 (returned P V f k)) := by
  classical
  let a := fun k : ℝ => if hk : b ≤ P.R*k then (opt_exists P mono right hk).choose else b
  have ha (k : ℝ) (hk : b ≤ P.R*k) : P.Opt (Ici b) V k (a k) := by
    dsimp [a]
    rw [dif_pos hk]
    exact (opt_exists P mono right hk).choose_spec
  have rise {u v : ℝ} (hu : b ≤ P.R*u) (h : u < v) :=
    hu.trans (mul_le_mul_of_nonneg_left h.le P.return_pos.le)
  have best (k : ℝ) (hk : b ≤ P.R*k) :
      ∃ y, P.Opt (Ici b) V k y ∧ ∀ z, P.Opt (Ici b) V k z → z ≤ y := by
    obtain ⟨y,_,_,hy⟩ := best_limit (k:=k) right (fun t ht => ha t (rise hk ht))
    exact ⟨y,hy⟩
  let f := fun k : ℝ => if hk : b ≤ P.R*k then (best k hk).choose else b
  have hf (k : ℝ) (hk : b ≤ P.R*k) :
      P.Opt (Ici b) V k (f k) ∧ ∀ z, P.Opt (Ici b) V k z → z ≤ f k := by
    dsimp [f]
    rw [dif_pos hk]
    exact (best k hk).choose_spec
  refine ⟨f,fun k hk => (hf k hk).1,?_⟩
  intro k hk
  obtain ⟨y,hy,hv,ho,hu⟩ := best_limit (k:=k) right (fun t ht => (hf t (rise hk ht)).1)
  have eq : y = f k := le_antisymm ((hf k hk).2 _ ho) (hu _ (hf k hk).1)
  subst y
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] k) (𝓝 k) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (((ht.const_mul P.R).sub hy).rpow_const (Or.inr P.d_pos.le)).add (hv.const_mul P.δ)

end Extension
end GlobalStrictSaving.Market

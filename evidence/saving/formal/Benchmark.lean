import TailOriginal
import VariableRatio
import VariableStair

/-!
Classification at the return benchmark. The two alternatives are either
a repeated rule at one zero of the gain or an increasing staircase with
varying multipliers. The last theorem includes both sides of the benchmark.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
variable {P : Market} {m x : ℝ}

lemma repeated_or_variable (low : P.η*P.B ≤ 1-P.δ) (hm : 0 < m)
    (hm1 : m < 1) (hp : m^P.γ = P.η*P.R)
    (hx : 1 < x) (hxR : x < P.R) (hxg : 0 ≤ P.gain m x) :
    (∃ y : ℝ, P.Root y m) ∨
      (∀ y : ℝ, 1 < y → y ≤ P.R-m*P.B → 0 < P.gain m y) := by
  by_cases good : ∀ y : ℝ, 1 < y → y ≤ P.R-m*P.B → 0 < P.gain m y
  · exact Or.inr good
  left
  push Not at good
  obtain ⟨z,hz,hzK,hzg⟩ := good
  have hzR := hzK.trans_lt (sub_lt_self _ (mul_pos hm P.B_pos))
  have hc := P.gain_continuousOn m
  rcases le_total x z with h|h
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc' h (hc.mono (Icc_subset_Icc hx.le hzR.le))
      (show (0:ℝ) ∈ Icc (P.gain m z) (P.gain m x) from ⟨hzg,hxg⟩)
    exact ⟨y,root_of_gain low hm hm1 hp (hx.trans_le hy.1) (hy.2.trans_lt hzR) he
      (fun hh => (hh.not_ge (hy.2.trans hzK)).elim)⟩
  have c := hc.mono (Icc_subset_Icc hz.le hxR.le)
  let S := Icc z x ∩ (P.gain m) ⁻¹' Ici 0
  have cs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨y,hmin⟩ := cs.exists_isLeast ⟨x,⟨h,le_rfl⟩,hxg⟩
  have hzy : z ≤ y := hmin.1.1.1
  have hyx : y ≤ x := hmin.1.1.2
  have hg : 0 ≤ P.gain m y := hmin.1.2
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hzy
    (c.mono (Icc_subset_Icc le_rfl hyx))
    (show (0:ℝ) ∈ Icc (P.gain m z) (P.gain m y) from ⟨hzg,hg⟩)
  have hyu : y ≤ u := hmin.2 ⟨⟨hu.1,hu.2.trans hyx⟩,he.ge⟩
  have zero : P.gain m y = 0 := by rwa [le_antisymm hyu hu.2]
  refine ⟨y,root_of_gain low hm hm1 hp (hz.trans_le hzy) (hyx.trans_lt hxR) zero ?_⟩
  intro hky
  have hy' := hzK.trans_lt hky
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hy')] with t ht hzt
  have hty : t < y := ht
  exact lt_of_not_ge (fun hn => hty.not_ge (hmin.2 ⟨⟨hzt.le,hty.le.trans hyx⟩,hn⟩))

theorem benchmark_growth (eq : P.η*P.B = 1-P.δ) (h : P.growthPossible) :
    ∃ f : ℝ → ℝ, P.Equilibrium f ∧ ∀ k : ℝ, P.a ≤ k → 0 < k → k < f k := by
  have h0 := mul_pos P.η_pos P.return_pos
  have h1 : P.η*P.R < 1 := by unfold B at eq;linarith only [eq,P.η_lt]
  have hm : 0 < P.delayCoefficient := Real.rpow_pos_of_pos h0 _
  have hm1 : P.delayCoefficient < 1 := Real.rpow_lt_one h0.le h1 (inv_pos.mpr P.gamma_pos)
  have hp : P.delayCoefficient^P.γ = P.η*P.R := Real.rpow_inv_rpow h0.le P.gamma_pos.ne'
  obtain ⟨x,hx,hxR,hxg⟩ := h
  rcases repeated_or_variable eq.le hm hm1 hp hx hxR hxg with ⟨y,root⟩|good
  · obtain ⟨f,e,hf⟩ := root.saving
    exact ⟨f,e,fun k _ hk => hf k hk⟩
  obtain ⟨r,a,steps⟩ := variable_ratios eq hm hm1 hp good
  obtain ⟨g,V,law⟩ := variable_stair hm hm1 hp steps
  obtain ⟨f,e,hf,_⟩ := preserve_tail law zero_lt_one eq.ge
  exact ⟨f,e,fun k _ hk => hf k hk⟩

def someSaving (P : Market) := ∃ g : ℝ → ℝ, P.Equilibrium g ∧
  ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ k < g k

def fullSaving (P : Market) := ∃ g : ℝ → ℝ, P.Equilibrium g ∧
  ∀ k : ℝ, P.a ≤ k → 0 < k → k < g k

theorem benchmark_classification (h : P.R = 1+(1-P.δ)/(P.β*P.δ)) :
    P.Equilibrium id ∧
    (∀ g, P.Equilibrium g →
      (∀ k, P.a ≤ k → 0 < k → g k = k) ∨ (∀ k, P.a ≤ k → 0 < k → k < g k)) ∧
    (P.someSaving ↔ 1 < P.δ*P.R ∧ P.growthPossible) ∧
    (P.growthPossible ↔ P.fullSaving) := by
  have eq : P.η*P.B = 1-P.δ := by
    rw [B,h,add_sub_cancel_left]
    exact mul_div_cancel₀ _ P.η_pos.ne'
  have some_of_all : P.fullSaving → P.someSaving := by
    rintro ⟨g,e,hg⟩
    have hp := add_pos_of_nonneg_of_pos P.floor_nonneg zero_lt_one
    have ha := le_add_of_nonneg_right (a:=P.a) zero_le_one
    exact ⟨g,e,_,ha,hp,hg _ ha hp⟩
  have need : P.someSaving → 1 < P.δ*P.R ∧ P.growthPossible := by
    rintro ⟨g,e,k,hk,hp,hs⟩
    obtain ⟨x,hx⟩ := e.delay_witness hk hp hs
    have h0 := mul_pos P.η_pos P.return_pos
    have h1 : P.η*P.R < 1 := by unfold B at eq;linarith only [eq,P.η_lt]
    have hm : 0 < P.delayCoefficient := Real.rpow_pos_of_pos h0 _
    have hm1 : P.delayCoefficient < 1 := Real.rpow_lt_one h0.le h1 (inv_pos.mpr P.gamma_pos)
    refine ⟨passes_implies_return hx,x,hx.1,hx.2.1,sub_nonneg.mpr ?_⟩
    simpa only [mul_assoc] using hx.2.2 _ (P.delay_range hx.1 hm hm1)
  refine ⟨hold_equilibrium eq,?_,⟨need,fun t => some_of_all (benchmark_growth eq t.2)⟩,
    ⟨benchmark_growth eq,fun t => (need (some_of_all t)).2⟩⟩
  intro g e
  by_cases holds : ∃ k, P.a ≤ k ∧ 0 < k ∧ g k = k
  · obtain ⟨k,hk,hp,hh⟩ := holds
    exact Or.inl (hold_spreads e eq hk hp hh)
  right
  intro k hk hp
  exact lt_of_le_of_ne (no_drop_at_benchmark e h hk hp) (fun hh => holds ⟨k,hk,hp,hh.symm⟩)

/-- All returns at or below the benchmark, including any nonnegative
floor. The single action in gain is the computed best delay. -/
theorem sharp_test (P : Market) (h : P.R ≤ 1+(1-P.δ)/(P.β*P.δ)) :
    (P.someSaving ↔ 1 < P.δ*P.R ∧ P.growthPossible) ∧
    (P.growthPossible ↔ P.fullSaving) := by
  rcases h.eq_or_lt with eq|lt
  · exact (benchmark_classification eq).2.2
  exact ⟨low_return_iff P lt,(low_classification lt).2⟩

#print axioms benchmark_classification
#print axioms sharp_test
end GlobalStrictSaving.Market

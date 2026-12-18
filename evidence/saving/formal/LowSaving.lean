import BlockSaving
import NormalizeGain
import BendFactor

/-!
An exact equivalence below the benchmark. The equilibrium hypothesis uses
the ordinary discounted sum of the policy itself. A single inequality in
one scalar variable suffices, including equality at an interior tangency.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

variable {P : Market} {m x : ℝ}

/-- The minimizing deposit at unit wealth lies in the delay interval. -/
lemma delay_range (P : Market) (hx : 1 < x) (hm : 0 < m) (hm1 : m < 1) :
    P.aim x m 1 ∈ Icc 1 x := by
  refine ⟨le_max_left _ _,max_le hx.le ((div_le_iff₀ (add_pos P.return_pos hm)).mpr ?_)⟩
  have hxm := hm1.trans hx
  linarith only [mul_pos (sub_pos.mpr hxm) (sub_pos.mpr P.return_gt),
    mul_pos hm (sub_pos.mpr hx)]

/-- A first zero is a certificate for the repeated rule. If the maximizer
is interior the proof checks the right-hand slope at the second segment.
No strict inequality for the gain itself is needed. -/
theorem root_of_gain (low : P.η*P.B ≤ 1-P.δ) (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ = P.η*P.R) (hx : 1 < x) (hxR : x < P.R)
    (zero : P.gain m x = 0)
    (left : P.R-m*P.B < x → ∀ᶠ y in 𝓝[<] x, P.gain m y < 0) :
    P.Root x m := by
  have balance := (sub_eq_zero.mp zero).symm
  by_cases active : P.R-m*P.B < x
  · have hx0 := Real.rpow_pos_of_pos (sub_pos.mpr hxR) P.d
    rw [gain_normalized hx hxR hm hp active] at zero
    have h0 := (mul_eq_zero.mp zero).resolve_left hx0.ne'
    have hl : ∀ᶠ y in 𝓝[<] x, P.normGain m y < 0 := by
      filter_upwards [left active, eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx),
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds active),
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hxR)] with y hg hy ha hr
      rw [gain_normalized hy hr hm hp ha] at hg
      exact neg_of_mul_neg_right hg (Real.rpow_nonneg (sub_nonneg.mpr hr.le) _)
    obtain ⟨hr,hs⟩ := Turning.ratio_bound hx hxR hm hm1 hp low active h0 hl
    obtain ⟨hrange,hbend⟩ := bend_slope hx hxR hm hm1 hp active hr hs
    exact ⟨hx,hxR,hm,hm1,hp,hrange,fun _ => hbend,balance⟩
  · have hφ : x ≤ P.pivot x m := by
      apply (le_div_iff₀ (mul_pos hm P.return_pos)).mpr
      have hK := le_of_not_gt active
      unfold B at hK
      linarith only [mul_le_mul_of_nonneg_left hK (zero_le_one.trans hx.le)]
    exact ⟨hx,hxR,hm,hm1,hp,(P.delay_range hx hm hm1).2.trans hφ,
      fun h => (not_lt.mpr hφ h).elim,balance⟩

def delayCoefficient (P : Market) := (P.η*P.R)^P.γ⁻¹

private lemma delay_parameters (low : P.η*P.B < 1-P.δ) :
    0 < P.delayCoefficient ∧ P.delayCoefficient < 1 ∧
      P.delayCoefficient^P.γ = P.η*P.R := by
  have h := mul_pos P.η_pos P.return_pos
  have h1 : P.η*P.R < 1 := by
    unfold B at low
    linarith only [low,P.η_lt]
  exact ⟨Real.rpow_pos_of_pos h _,Real.rpow_lt_one h.le h1 (inv_pos.mpr P.gamma_pos),
    Real.rpow_inv_rpow h.le P.gamma_pos.ne'⟩

/-- The scalar test involves just one intermediate action, evaluated
with the explicit continuation for geometric growth. -/
def growthPossible (P : Market) : Prop :=
  ∃ x : ℝ, 1 < x ∧ x < P.R ∧ 0 ≤ P.gain P.delayCoefficient x

theorem growth_suffices (low : P.η*P.B < 1-P.δ) (h : P.growthPossible) :
    ∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, P.a ≤ k → 0 < k → k < g k := by
  obtain ⟨hm,hm1,hp⟩ := delay_parameters low
  obtain ⟨x,hx,hxR,hs⟩ := h
  obtain ⟨y,hy,hyR,h0,hneg⟩ := first_zero low hm hm1 hx hxR hs
  have left : ∀ᶠ z in 𝓝[<] y, P.gain P.delayCoefficient z < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy)] with z hzy hz
    exact hneg z hz hzy
  obtain ⟨g,e,s⟩ := (root_of_gain low.le hm hm1 hp hy hyR h0 (fun _ => left)).saving
  exact ⟨g,e,fun k _ hk => s k hk⟩

theorem growth_necessary (low : P.η*P.B < 1-P.δ) {g : ℝ → ℝ} (e : P.Equilibrium g)
    {k : ℝ} (hk : P.a ≤ k) (hk0 : 0 < k) (hs : k < g k) :
    P.growthPossible := by
  obtain ⟨hm,hm1,_⟩ := delay_parameters low
  obtain ⟨x,hx,hxR,h⟩ := e.delay_witness hk hk0 hs
  refine ⟨x,hx,hxR,sub_nonneg.mpr ?_⟩
  simpa only [mul_assoc] using h _ (P.delay_range hx hm hm1)

/-- The same test answers whether any equilibrium saves anywhere and
whether an equilibrium saves at every positive balance. -/
theorem low_classification
    (low : P.R < 1 + (1-P.δ)/(P.β*P.δ)) :
    ((∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ k < g k) ↔
         P.growthPossible) ∧
    (P.growthPossible ↔
        ∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, P.a ≤ k → 0 < k → k < g k) := by
  have lr : P.η*P.B < 1-P.δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ P.η_pos).mp (by unfold B η; linarith only [low])
  have some_of_all :
      (∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, P.a ≤ k → 0 < k → k < g k) →
      (∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ k < g k) := by
    rintro ⟨g,e,h⟩
    have hp := add_pos_of_nonneg_of_pos P.floor_nonneg zero_lt_one
    have ha := le_add_of_nonneg_right (a:=P.a) zero_le_one
    exact ⟨g,e,_,ha,hp,h _ ha hp⟩
  have need :
      (∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ k < g k) →
      P.growthPossible := by
    rintro ⟨g,e,k,hk,hp,hs⟩
    exact growth_necessary lr e hk hp hs
  exact ⟨⟨need,fun h => some_of_all (growth_suffices lr h)⟩,
    ⟨growth_suffices lr,fun h => need (some_of_all h)⟩⟩

#print axioms root_of_gain
#print axioms growth_suffices
#print axioms low_classification
end GlobalStrictSaving.Market

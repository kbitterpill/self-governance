import DrawAll
import Proportional

/-!
The sign classification in the range 0 < γ < 1. Users of this module
can start with stationary_signs and delays_exact. Equilibrium always
means feasibility and optimality against every affordable next wealth,
using the actual discounted sum. There is no restriction to reachable
states, and there is no upper bound on wealth.
-/
noncomputable section
open Set
namespace GlobalStrictSaving.Market

def reference (P : Market) := 1+(1-P.δ)/(P.β*P.δ)
def someDraw (P : Market) := ∃ g : ℝ → ℝ, P.Equilibrium g ∧
  ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ g k < k
def drawPlan (P : Market) := ∃ g : ℝ → ℝ, P.Equilibrium g ∧
  (∀ k, P.a ≤ k → g k ≤ k) ∧ ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ g k < k

variable {P : Market}

theorem fullSaving.some (h : P.fullSaving) : P.someSaving := by
  obtain ⟨g,e,hg⟩ := h
  have hp := add_pos_of_nonneg_of_pos P.floor_nonneg zero_lt_one
  have ha := le_add_of_nonneg_right (a:=P.a) zero_le_one
  exact ⟨g,e,_,ha,hp,hg _ ha hp⟩

lemma low_iff (P : Market) : P.R < P.reference ↔ P.η*P.B < 1-P.δ := by
  rw [mul_comm,← lt_div_iff₀ P.η_pos,B,reference,η]
  constructor <;> intro h <;> linarith only [h]

theorem low_plan (low : P.R < P.reference) : P.drawPlan := by
  have lh := P.low_iff.mp low
  rcases P.floor_nonneg.eq_or_lt with zero|pos
  · obtain ⟨g,e,falls⟩ := proportional_below lh zero.symm
    refine ⟨g,e,?_,1,zero ▸ zero_le_one,zero_lt_one,falls 1 zero_lt_one⟩
    intro k hk
    rcases (P.floor_nonneg.trans hk).eq_or_lt with eq|hp
    · subst k; simpa using (e.feasible _ hk).2
    exact (falls _ hp).le
  obtain ⟨g,e,w,t,ht,h⟩ := draw_positive lh pos
  obtain ⟨k,hk,hkt⟩ := exists_between ht
  exact ⟨g,e,w,k,hk.le,pos.trans hk,(h k ⟨hk.le,hkt⟩).trans_lt hk⟩

/-- Across all returns a single growth factor beating every two-period
delay is necessary and sufficient. Above the benchmark existence of
a proportional equilibrium supplies the converse. -/
theorem delays_exact (P : Market) :
    (P.someSaving ↔ ∃ x : ℝ, P.passesDelayTest x) ∧ (P.someSaving ↔ P.fullSaving) := by
  have need : P.someSaving → ∃ x : ℝ, P.passesDelayTest x := by
    rintro ⟨g,e,k,hk,hp,hg⟩
    exact e.delay_witness hk hp hg
  have build : (∃ x : ℝ, P.passesDelayTest x) → P.fullSaving := by
    rintro ⟨x,hx,hxR,h⟩
    by_cases hi : P.High
    · exact proportional_above (P.high_iff.mp hi)
    have low := le_of_not_gt (mt P.high_iff.mpr hi)
    have bound := le_of_not_gt hi
    have h1 : P.η*P.R < 1 := by
      unfold B at low
      linarith only [P.η_lt,low]
    have hm : 0 < P.delayCoefficient :=
      Real.rpow_pos_of_pos (mul_pos P.η_pos P.return_pos) _
    have hm1 : P.delayCoefficient < 1 := Real.rpow_lt_one
      (mul_pos P.η_pos P.return_pos).le h1 (inv_pos.mpr P.gamma_pos)
    refine (sharp_test P bound).2.mp ⟨x,hx,hxR,sub_nonneg.mpr ?_⟩
    simpa only [mul_assoc] using h _ (P.delay_range hx hm hm1)
  exact ⟨⟨need,fun h => (build h).some⟩,⟨fun h => build (need h),fun h => h.some⟩⟩

/-- Nonemptiness, both directions of the delay test, the exact return
test for falls, strict growth for every rule at high returns, the
dichotomy at the benchmark and coexistence whenever the lower test
passes. The result is uniform in the nonnegative floor. -/
theorem stationary_signs (P : Market) :
    (∃ g, P.Equilibrium g) ∧
    (P.someDraw ↔ P.R < P.reference) ∧
    (P.someSaving ↔ ∃ x : ℝ, P.passesDelayTest x) ∧
    (P.someSaving ↔ P.fullSaving) ∧
    (P.reference < P.R → ∀ g, P.Equilibrium g →
      ∀ k, P.a ≤ k → 0 < k → k < g k) ∧
    (P.R = P.reference → P.Equilibrium id ∧ ∀ g, P.Equilibrium g →
      (∀ k, P.a ≤ k → 0 < k → g k = k) ∨ (∀ k, P.a ≤ k → 0 < k → k < g k)) ∧
    (P.R < P.reference → P.drawPlan) ∧
    (P.R ≤ P.reference → (P.someSaving ↔ 1 < P.δ*P.R ∧ P.growthPossible)) := by
  obtain ⟨h₁,h₂⟩ := delays_exact P
  refine ⟨?_,⟨?_,?_⟩,h₁,h₂,?_,?_,low_plan,fun h => (sharp_test P h).1⟩
  · rcases lt_trichotomy P.R P.reference with hl|he|hh
    · obtain ⟨g,e,_⟩ := low_plan hl
      exact ⟨g,e⟩
    · exact ⟨id,(benchmark_classification he).1⟩
    obtain ⟨g,e,_⟩ := proportional_above (P.high_iff.mp hh)
    exact ⟨g,e⟩
  · rintro ⟨g,e,k,hk,hp,hg⟩
    by_contra! h
    rcases h.eq_or_lt with h0|h0
    · exact hg.not_ge (no_drop_at_benchmark e h0.symm hk hp)
    exact hg.not_ge (e.strict_saving h0 hk hp).le
  · intro hl
    obtain ⟨g,e,_,w⟩ := low_plan hl
    exact ⟨g,e,w⟩
  · exact fun hh _ e _ hk hp => e.strict_saving hh hk hp
  · intro he
    have f := benchmark_classification he
    exact ⟨f.1,f.2.1⟩

#print axioms delays_exact
#print axioms stationary_signs
end GlobalStrictSaving.Market

import CompactWitness
import Deviation

/-!
If one self saves strictly at any feasible balance, there is an interior
geometric growth factor passing all two-period delay comparisons. The
only preference restriction beyond the game itself is low curvature.
-/

open Set
noncomputable section
namespace GlobalStrictSaving.Market
variable {P : Market} {g : ℝ → ℝ}

namespace SavingTest

lemma realized_candidate (e : P.Equilibrium g) {k : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hs : k ≤ g k) :
    ratio g k ∈ candidates P (sSup (values P g)) := by
  have hr : 1 ≤ ratio g k := (one_le_div hp).mpr hs
  have hm : P.v g k ≤ sSup (values P g) :=
    le_csSup (bounded e) ⟨k,hk,hp,hs,rfl⟩
  refine ⟨⟨hr,(e.feasible.ratio_bounds hk hp).2.1⟩,mem_iInter.mpr ?_⟩
  intro y
  exact (e.two_date_necessary hk hp (le_min y.property.1 hr) (min_le_right _ _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hm (mul_pos P.beta_pos P.gap).le) le_rfl)

end SavingTest
open SavingTest

/-- This necessary condition uses the original value series and all
affordable deviations, with no bounds on growth other than feasibility. -/
theorem Equilibrium.delay_witness (e : P.Equilibrium g) {k : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hs : k < g k) :
    ∃ x : ℝ, P.passesDelayTest x := by
  let N := sSup (values P g)
  have mem : P.v g k ∈ values P g := ⟨k,hk,hp,hs.le,rfl⟩
  have hn : P.B^P.d / (1-P.δ) < N :=
    (e.strict_benchmark hk hp hs).trans_le (le_csSup (bounded e) mem)
  obtain ⟨x,hx,hmax⟩ := (compact_candidates P N).exists_isMaxOn
    ⟨_,realized_candidate e hk hp hs.le⟩ (cont_bound P N).continuousOn
  refine ⟨x,sufficient_bound hn hx ?_⟩
  apply csSup_le (show (values P g).Nonempty from ⟨_,mem⟩)
  rintro _ ⟨t,ht,ht',hgt,rfl⟩
  exact (realized_bound e ht ht' hgt).trans (hmax (realized_candidate e ht ht' hgt))

/-- In particular, failure for every growth factor forces weak
dissaving at every feasible state. -/
theorem Equilibrium.no_witness_no_growth (e : P.Equilibrium g)
    (h : ¬∃ x : ℝ, P.passesDelayTest x) :
    ∀ k, P.a ≤ k → g k ≤ k := by
  intro k hk
  by_contra! hs
  rcases (P.floor_nonneg.trans hk).eq_or_lt with he|hp
  · subst k
    have ht := (e.feasible 0 hk).2
    linarith
  · exact h (e.delay_witness hk hp hs)

#print axioms Equilibrium.delay_witness
#print axioms Equilibrium.no_witness_no_growth
end GlobalStrictSaving.Market

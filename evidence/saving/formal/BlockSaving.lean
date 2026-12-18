import BlockOrder
import BlockShape
import BlockOptimal
import BlockValue

/-!
A finite list of scalar comparisons implies an equilibrium saving strictly
at every positive balance, with actual values and unrestricted deviations.
-/

open Set
namespace GlobalStrictSaving.Market
variable {P : Market} {x m : ℝ}

lemma Root.block (r : P.Root x m) : P.Block x (P.aim x m) (P.cellV x m) := by
  have s := root_shape r
  refine ⟨r.gt,r.lt,s.start,s.mem,fun w hw => (s.affordable _ hw).le,?_,s.bounded,
    cell_optimal r s,?_⟩
  · intro k hk
    have hw := Repeated.rescale r.gt hk
    rw [s.flat _ (s.mem _ hw) (s.range _ hw)]
    rfl
  · have ht : 1 ∈ Icc (1/x) 1 :=
      ⟨(div_le_one (zero_lt_one.trans r.gt)).mpr r.gt.le,le_rfl⟩
    rw [score,mul_one,s.base,s.flat _ (s.mem _ ht) (s.range _ ht)]
    exact r.balance

/-- No constraint on deviations beyond the budget. The constructor defines
a rule on the whole positive half line and restricts it to the floor. -/
theorem Root.saving (r : P.Root x m) :
    ∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, 0 < k → k < g k := by
  apply Repeated.realize r.block
  intro g W grid k y hk hy hyk
  exact grid_optimal r.block grid (Repeated.covers r.gt) hk hy hyk

#print axioms Root.saving
end GlobalStrictSaving.Market

import TailUnion
import HoldSpread

/-!
Complete the lower end of the rule. Restore the forced zero state and
restrict to the actual floor. The result uses the original discounted sum.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Extension
variable {P : Market} {g V : ℝ → ℝ} {b : ℝ}

lemma spread_above (h : 1-P.δ ≤ P.η*P.B) : NoHoldBelowGrowth P := by
  intro b hb f eqm hf y hy
  let Q := P.atFloor b hb.le
  have he : Q.η*Q.B = 1-Q.δ ∨ Q.High := by
    rcases h.eq_or_lt with e|e
    · exact Or.inl e.symm
    exact Or.inr (Q.high_iff.mpr e)
  rcases he with h0|h0
  · exact hold_spreads (P:=Q) eqm h0 le_rfl hb hf y hy (hb.trans_le hy)
  exact ((Equilibrium.strict_saving (P:=Q) eqm h0 le_rfl hb).ne' hf).elim

lemma original (h : P.TailLaw (Ioi 0) g V) :
    ∃ f : ℝ → ℝ, P.Equilibrium f ∧ EqOn f g (Ioi 0) ∧
      ∀ k : ℝ, P.a ≤ k → 0 < k → P.V f k = V k := by
  let f := fun k : ℝ => if 0 < k then g k else 0
  let Z := fun k : ℝ => if 0 < k then V k else 0
  have hf : EqOn f g (Ioi 0) := fun _ hk => if_pos hk
  have hz : EqOn Z V (Ioi 0) := fun _ hk => if_pos hk
  have fe : P.Feasible f := by
    intro k hk
    rcases (P.floor_nonneg.trans hk).eq_or_lt with he|hp
    · subst k; simp only [f,lt_self_iff_false,if_false,mul_zero];exact ⟨hk,le_rfl⟩
    rw [hf hp]
    exact ⟨hk.trans (h.rise k hp).le,h.budget k hp⟩
  have recu (k : ℝ) (hk : P.a ≤ k) : Z k = (P.R*k-f k)^P.d+P.δ*Z (f k) := by
    rcases (P.floor_nonneg.trans hk).eq_or_lt with he|hp
    · subst k;simp [Z,f,Real.zero_rpow P.d_pos.ne']
    rw [hf hp,hz hp,hz (hp.trans (h.rise _ hp))]
    exact h.recu _ hp
  have bd (k : ℝ) (hk : P.a ≤ k) : 0 ≤ Z k ∧ Z k ≤ P.ceiling*k^P.d := by
    rcases (P.floor_nonneg.trans hk).eq_or_lt with he|hp
    · subst k;simp [Z,Real.zero_rpow P.d_pos.ne']
    rw [hz hp]
    exact h.bound _ hp
  have val {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) : P.V f k = V k :=
    (value_unique fe recu bd hk).symm.trans (hz hp)
  refine ⟨f,⟨fe,?_⟩,hf,fun _ hk hp => val hk hp⟩
  intro k hk y hy hc
  rw [P.actual_eq,P.actual_eq]
  unfold utility
  rw [←mul_div_assoc,←add_div,←mul_div_assoc,←add_div]
  apply (div_le_div_iff_of_pos_right P.d_pos).mpr
  refine Repeated.all_actions fe hk ?_ y hy hc
  intro t ht hp htc
  have hk0 := pos_of_mul_pos_right (hp.trans_le htc) P.return_pos.le
  have hj : 0 < f k := by rw [hf hk0];exact hk0.trans (h.rise _ hk0)
  rw [score,score,val ht hp,val (fe _ hk).1 hj,hf hk0]
  exact h.optimal k hk0 t hp htc

end Extension

/-- A positive lower end is dispensable for any rising tail satisfying
the displayed conditions at or above the benchmark. Every incumbent
choice and value on the common domain survives. -/
theorem preserve_tail {P : Market} {g V : ℝ → ℝ} {b : ℝ}
    (h : P.TailLaw (Ici b) g V) (hb : 0 < b) (high : 1-P.δ ≤ P.η*P.B) :
    ∃ f : ℝ → ℝ, P.Equilibrium f ∧ (∀ k : ℝ, 0 < k → k < f k) ∧
      ∀ k : ℝ, P.a ≤ k → b ≤ k → f k = g k ∧ P.V f k = V k := by
  obtain ⟨j,Z,law,hj,hz⟩ := Extension.extend h hb (Extension.spread_above high)
  obtain ⟨f,e,hf,hv⟩ := Extension.original law
  refine ⟨f,e,?_,?_⟩
  · intro k hk
    rw [hf hk]
    exact law.rise _ hk
  · intro k hk hk'
    have hp := hb.trans_le hk'
    exact ⟨(hf hp).trans (hj hk'),(hv k hk hp).trans (hz hk')⟩

#print axioms preserve_tail
end GlobalStrictSaving.Market

import GlobalStrictSaving

/-!
The sharp saving test, necessity. The compact set is a set of growth
factors, not a set of equilibrium policies. No continuity of the policy
or of the value at a jump is used.
-/
open Set
noncomputable section
namespace GlobalStrictSaving.Market
variable {P : Market} {g : ℝ → ℝ}

def growthValue (P : Market) (x : ℝ) : ℝ :=
  (P.R-x)^P.d / (1-P.δ * x^P.d)

/-- The current payoff from immediate growth beats every two-period
delay through an intermediate ratio between one and the proposed factor. -/
def passesDelayTest (P : Market) (x : ℝ) : Prop :=
  1 < x ∧ x < P.R ∧ ∀ y ∈ Icc (1 : ℝ) x,
    (P.R-y)^P.d + P.η * ((P.R*y-x)^P.d + P.δ*x^P.d*P.growthValue x) ≤
      (P.R-x)^P.d + P.η*x^P.d*P.growthValue x

namespace SavingTest

/-- All normalized values at nondeclining states. -/
def values (P : Market) (g : ℝ → ℝ) : Set ℝ :=
  {u | ∃ k, P.a ≤ k ∧ 0 < k ∧ k ≤ g k ∧ P.v g k = u}

lemma bounded (e : P.Equilibrium g) : BddAbove (values P g) := by
  refine ⟨P.ceiling,?_⟩
  rintro _ ⟨k,_,hp,_,rfl⟩
  exact e.feasible.upper k hp.le

/-- At the common upper value N, every realized nondeclining ratio must
satisfy these tests. Using min y x makes the tested domain independent of x. -/
def candidates (P : Market) (N : ℝ) : Set ℝ :=
  Icc 1 P.R ∩ ⋂ y : Icc (1 : ℝ) P.R,
    {x : ℝ | (P.R-min (y : ℝ) x)^P.d + P.η*(P.R*min (y : ℝ) x-x)^P.d ≤
      P.β*(1-P.δ)*N + (1-P.β+P.η)*(P.R-x)^P.d}

def bound (P : Market) (N x : ℝ) : ℝ :=
  (P.R-x)^P.d + P.δ*x^P.d*N

lemma compact_candidates (P : Market) (N : ℝ) : IsCompact (candidates P N) := by
  refine isCompact_Icc.inter_right (isClosed_iInter fun y => ?_)
  have hmin : Continuous (fun x : ℝ => min (y : ℝ) x) :=
    continuous_const.min continuous_id
  have hpow := Real.continuous_rpow_const P.d_pos.le
  exact isClosed_le
    ((hpow.comp (continuous_const.sub hmin)).add
      (continuous_const.mul (hpow.comp ((continuous_const.mul hmin).sub continuous_id))))
    (continuous_const.add (continuous_const.mul (hpow.comp (continuous_const.sub continuous_id))))

lemma cont_bound (P : Market) (N : ℝ) : Continuous (bound P N) := by
  have h := Real.continuous_rpow_const P.d_pos.le
  exact (h.comp (continuous_const.sub continuous_id)).add
    ((continuous_const.mul h).mul continuous_const)

lemma denominator {x : ℝ} (hx : x ∈ Icc 1 P.R) : 0 < 1-P.δ*x^P.d := by
  apply sub_pos.mpr
  have hp := Real.rpow_le_rpow (zero_le_one.trans hx.1) hx.2 P.d_pos.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp P.delta_pos.le) P.finite

lemma sufficient_bound {N x : ℝ}
    (hn : P.B^P.d / (1-P.δ) < N) (hx : x ∈ candidates P N)
    (h : N ≤ bound P N x) : P.passesDelayTest x := by
  have hg : N ≤ P.growthValue x := by
    apply (le_div_iff₀ (denominator hx.1)).mpr
    unfold bound at h
    linarith
  have lo : 1 < x := by
    rcases hx.1.1.eq_or_lt with he|he
    · subst x
      unfold growthValue at hg
      rw [Real.one_rpow,mul_one] at hg
      exact (hn.not_ge hg).elim
    · exact he
  have hi : x < P.R := by
    rcases hx.1.2.eq_or_lt with he|he
    · subst x
      have hp := (div_pos (Real.rpow_pos_of_pos P.B_pos P.d) P.gap).trans hn
      unfold growthValue at hg
      rw [sub_self,Real.zero_rpow P.d_pos.ne',zero_div] at hg
      exact (hp.not_ge hg).elim
    · exact he
  have hg' : P.growthValue x * (1-P.δ*x^P.d) = (P.R-x)^P.d :=
    div_mul_cancel₀ _ (denominator hx.1).ne'
  refine ⟨lo,hi,?_⟩
  intro y hy
  have hz := mem_iInter.mp hx.2 (⟨y,hy.1,hy.2.trans hi.le⟩ : Icc (1:ℝ) P.R)
  change (P.R-min y x)^P.d + P.η*(P.R*min y x-x)^P.d ≤
    P.β*(1-P.δ)*N+(1-P.β+P.η)*(P.R-x)^P.d at hz
  rw [min_eq_left hy.2] at hz
  have hv := mul_le_mul_of_nonneg_left hg (mul_pos P.beta_pos P.gap).le
  have id' := congrArg (fun r => P.β*(1-P.δ)*r) hg'
  unfold η at hz ⊢
  linarith only [id',hv,hz]


/-- At every nondeclining state the next one also belongs to the set. -/
lemma realized_bound (e : P.Equilibrium g) {k : ℝ}
    (hk : P.a ≤ k) (hp : 0 < k) (hs : k ≤ g k) :
    P.v g k ≤ bound P (sSup (values P g)) (ratio g k) := by
  obtain ⟨ha,hr,he⟩ := e.feasible.ratio_bounds hk hp
  have hk' := (e.feasible k hk).1
  have hs' := e.ordered hk hs
  have htop : P.v g (g k) ≤ sSup (values P g) :=
    le_csSup (bounded e) ⟨g k,hk',hp.trans_le hs,hs',rfl⟩
  have hscaled : (ratio g k)^P.d * k^P.d = (g k)^P.d := by
    rw [← Real.mul_rpow ha hp.le,he]
  have hflow : (P.R-ratio g k)^P.d * k^P.d = P.flow g k := by
    rw [← Real.mul_rpow (sub_nonneg.mpr hr) hp.le,sub_mul,he]
    rfl
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp P.d)
  rw [e.feasible.scaled hk,e.feasible.recursion hk]
  have hz := mul_le_mul_of_nonneg_right htop
    (Real.rpow_nonneg (hp.trans_le hs).le P.d)
  rw [e.feasible.scaled hk',← hscaled] at hz
  unfold bound
  rw [add_mul,hflow]
  exact add_le_add le_rfl (by
    have hu := mul_le_mul_of_nonneg_left hz P.delta_pos.le
    linarith only [hu])

end SavingTest
end GlobalStrictSaving.Market

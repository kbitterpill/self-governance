import LowSaving

/-!
The delay test requires the discounted gross return to exceed one.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market
variable {P : Market} {x : ℝ}

private lemma planner_bound (hx : 1 < x) (hr : x < P.R)
    (hδ : P.δ*P.R ≤ 1) :
    P.growthValue x ≤ P.B^P.d/(1-P.δ) := by
  have hsum : P.d+P.γ=1 := sub_add_cancel _ _
  have a := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (sub_nonneg.mpr hr.le) P.B_pos.le hsum
  have y := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (zero_le_one.trans hx.le) (zero_le_one : (0:ℝ) ≤ 1) hsum
  rw [Real.one_rpow,mul_one,mul_one] at y
  have hval : (P.R-x)^P.d*P.B^P.γ + (x^P.d-1) ≤ P.B := by
    have id : P.d*(P.R-x)+P.γ*P.B+(P.d*x+P.γ-1)=P.B := by
      unfold d B; ring
    linarith only [a,y,id]
  have hn := sub_nonneg.mpr (Real.one_lt_rpow hx P.d_pos).le
  have hB : P.δ*P.B ≤ 1-P.δ := by unfold B; linarith only [hδ]
  apply (div_le_div_iff₀ (SavingTest.denominator (P:=P) ⟨hx.le,hr.le⟩) P.gap).mpr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.B_pos P.γ)
  rw [← mul_assoc (P.B^P.γ) (P.B^P.d), Turning.power_product P P.B_pos]
  linarith only [mul_le_mul_of_nonneg_right hB hn,mul_le_mul_of_nonneg_right hval P.gap.le]


theorem passes_implies_return (h : P.passesDelayTest x) : 1 < P.δ*P.R := by
  obtain ⟨hx,hr,pass⟩ := h
  by_contra! hδ
  have hbound := planner_bound hx hr hδ
  have t := pass 1 ⟨le_rfl,hx.le⟩
  rw [mul_one] at t
  have he : P.growthValue x * (1-P.δ*x^P.d) = (P.R-x)^P.d :=
    div_mul_cancel₀ _ (SavingTest.denominator (P:=P) ⟨hx.le,hr.le⟩).ne'
  have hold : P.β*(1-P.δ)*P.growthValue x ≤ P.β*P.B^P.d := by
    have a := (le_div_iff₀ P.gap).mp hbound
    rw [mul_assoc,mul_comm (1-P.δ)]
    exact mul_le_mul_of_nonneg_left a P.beta_pos.le
  have hf : (P.R-x)^P.d < P.B^P.d :=
    Real.rpow_lt_rpow (sub_nonneg.mpr hr.le) (sub_lt_sub_left hx _) P.d_pos
  have hi := mul_lt_mul_of_pos_left hf (sub_pos.mpr P.beta_lt)
  change P.B^P.d + P.η*((P.R-x)^P.d + P.δ*x^P.d*P.growthValue x) ≤ _ at t
  unfold η at t
  linarith only [hi, hold, t, congrArg (fun z => P.β*z) he,
    congrArg (fun z => P.β*P.δ*z) he]


/-- The exact test in the paper, in units of consumption to power d. -/
theorem low_return_iff (P : Market) (low : P.R < 1 + (1-P.δ)/(P.β*P.δ)) :
    (∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∃ k : ℝ, P.a ≤ k ∧ 0 < k ∧ k < g k) ↔
      1 < P.δ*P.R ∧ ∃ x : ℝ, 1 < x ∧ x < P.R ∧ 0 ≤ P.gain P.delayCoefficient x := by
  constructor
  · intro h
    have test := (low_classification low).1.mp h
    obtain ⟨g,e,k,hk,hp,hs⟩ := h
    obtain ⟨x,hx⟩ := e.delay_witness hk hp hs
    exact ⟨passes_implies_return hx,test⟩
  · exact fun h => (low_classification low).1.mpr h.2

#print axioms low_return_iff
end GlobalStrictSaving.Market

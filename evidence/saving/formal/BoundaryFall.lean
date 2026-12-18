import LowSaving

/-!
Strict loss from a fall at the benchmark return. In units of the
actual discounted sum, holding is an equilibrium. Strict concavity
makes its current payoff an upper bound with a strict gap at a fall.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

variable {P : Market} {g : ℝ → ℝ}

private lemma boundary_strict (eq : P.η*P.B = 1-P.δ) {k y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ P.R*k) (hne : y ≠ k) :
    (P.R*k-y)^P.d + P.η * P.hold y < (P.B*k)^P.d + P.η * P.hold k := by
  have hR := P.return_pos
  have hB := P.B_pos
  have hx : P.R*k-y ≠ P.B*y := by
    intro h
    apply hne
    apply mul_left_cancel₀ hR.ne'
    unfold B at h
    linarith only [h]
  have hw : P.B/P.R + 1/P.R = 1 := by
    rw [← add_div]
    unfold B
    field_simp
    ring
  have cent : P.B/P.R*(P.R*k-y)+1/P.R*(P.B*y)=P.B*k := by
    field_simp
    ring
  have hj := (Real.strictConcaveOn_rpow P.d_pos P.d_lt).2
    (show P.R*k-y ∈ Ici (0:ℝ) from sub_nonneg.mpr ha)
    (show P.B*y ∈ Ici (0:ℝ) from mul_nonneg hB.le hy)
    hx (div_pos hB hR) (div_pos one_pos hR) hw
  simp only [smul_eq_mul, cent] at hj
  have hj' : P.B*(P.R*k-y)^P.d + (P.B*y)^P.d < P.R*(P.B*k)^P.d := by
    field_simp at hj
    exact hj
  have eh (z : ℝ) : P.η*P.B*P.hold z = (P.B*z)^P.d := by
    rw [eq, P.hold_id]
  rw [show P.R*(P.B*k)^P.d = (P.B+1)*(P.B*k)^P.d by
    rw [show P.B+1=P.R by unfold B; ring]] at hj'
  apply lt_of_mul_lt_mul_left _ hB.le
  linarith only [hj',eh k,eh y]

private lemma boundary_weak (eq : P.η*P.B = 1-P.δ) {k y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ P.R*k) :
    (P.R*k-y)^P.d + P.η * P.hold y ≤ (P.B*k)^P.d + P.η * P.hold k := by
  by_cases he : y = k
  · rw [he,P.hold_eq]
  · exact (boundary_strict eq hy ha he).le

private lemma boundary_ordinary (eq : P.η*P.B = 1-P.δ) {k y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ P.R*k) (hf : y ≤ k) :
    (P.R*k-y)^P.d + P.δ * P.hold y ≤ (P.B*k)^P.d + P.δ * P.hold k := by
  have he := boundary_weak eq hy ha
  have hm : P.hold y ≤ P.hold k :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg P.B_pos.le hy)
        (mul_le_mul_of_nonneg_left hf P.B_pos.le) P.d_pos.le) P.gap.le
  linarith only [he, mul_nonneg (sub_nonneg.mpr P.η_lt.le) (sub_nonneg.mpr hm)]

/-- Compare a weak fall with the holding policy along its nonincreasing
path. The error after n periods is bounded at the original balance. -/
private lemma boundary_gap (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ) (n : ℕ)
    {k : ℝ} (hk : P.a ≤ k) (hf : g k ≤ k) :
    P.V g k - P.hold k ≤ P.δ^n * (P.ceiling * k^P.d) := by
  induction n generalizing k with
  | zero =>
    have hh : 0 ≤ P.hold k := div_nonneg
      (Real.rpow_nonneg (mul_nonneg P.B_pos.le (P.floor_nonneg.trans hk)) _) P.gap.le
    rw [pow_zero, one_mul]
    exact (sub_le_self _ hh).trans (e.feasible.V_le hk)
  | succ n ih =>
    have hg := e.feasible k hk
    have hg0 := P.floor_nonneg.trans hg.1
    have hnext := e.ordered hg.1 hf
    have hu := boundary_ordinary eq hg0 hg.2 hf
    have step : P.V g k - P.hold k ≤ P.δ*(P.V g (g k)-P.hold (g k)) := by
      have hr := e.feasible.recursion hk
      unfold flow at hr
      linarith only [hu, hr, P.hold_id k]
    have hmono := Real.rpow_le_rpow hg0 hf P.d_pos.le
    rw [pow_succ',mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left
      ((ih hg.1 hnext).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono P.ceiling_pos.le) (pow_nonneg P.delta_pos.le n)))
      P.delta_pos.le)

private lemma boundary_value (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    {k : ℝ} (hk : P.a ≤ k) (hf : g k ≤ k) : P.V g k ≤ P.hold k := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one P.delta_pos.le P.delta_lt).mul_const
    (P.ceiling*k^P.d)
  rw [zero_mul] at ht
  exact sub_nonpos.mp (ge_of_tendsto ht (Eventually.of_forall
    (fun n => boundary_gap e eq n hk hf)))

/-- A strictly falling action at the boundary loses strictly in current
payoff against the benchmark, even though the actual rule can have jumps. -/
theorem strict_drop {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    (eq : P.η*P.B = 1-P.δ) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) (hf : g k < k) :
    P.w g k < P.B^P.d + P.η * (P.B^P.d/(1-P.δ)) := by
  have hg := e.feasible k hk
  have hv := boundary_value e eq hg.1 (e.ordered hg.1 hf.le)
  have now : P.W g k < (P.B*k)^P.d + P.η * P.hold k :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hv P.η_pos.le) _).trans_lt
      (boundary_strict eq (P.floor_nonneg.trans hg.1) hg.2 hf.ne)
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hp P.d)).mpr
  unfold hold at now
  rw [Real.mul_rpow P.B_pos.le hp.le] at now
  exact now.trans_eq (by ring)

private lemma hold_feasible (P : Market) : P.Feasible id :=
  fun _ hk => ⟨hk,P.keep_feasible hk⟩

private lemma hold_value {k : ℝ} (hk : P.a ≤ k) : P.V id k = P.hold k := by
  have hr := (hold_feasible P).recursion hk
  simp only [flow,id_eq,P.hold_eq] at hr
  apply mul_left_cancel₀ P.gap.ne'
  rw [P.hold_id]
  linarith only [hr]

/-- The benchmark policy uses the actual infinite discounted sum and
compares against every feasible real action. -/
theorem hold_equilibrium {P : Market} (eq : P.η*P.B = 1-P.δ) : P.Equilibrium id := by
  refine ⟨hold_feasible P,?_⟩
  intro k hk y hy hf
  rw [P.actual_eq,P.actual_eq,hold_value hy,id_eq,hold_value hk,P.hold_eq]
  unfold utility
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,← add_div]
  exact (div_le_div_iff_of_pos_right P.d_pos).mpr
    (boundary_weak eq (P.floor_nonneg.trans hy) hf)

#print axioms strict_drop
#print axioms hold_equilibrium
end GlobalStrictSaving.Market

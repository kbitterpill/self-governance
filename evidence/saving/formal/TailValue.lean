import TailChoice

/-!
A value specified recursively on an upper interval is uniquely determined
by the rule and the common growth bound. This converts a tail into the
original equilibrium definition, including when its lower end is zero.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Extension
variable {P : Market} {g V : ℝ → ℝ} {b k : ℝ}

lemma value_unique (hg : P.Feasible g)
    (recu : ∀ k, P.a ≤ k → V k = (P.R*k-g k)^P.d+P.δ*V (g k))
    (bound : ∀ k, P.a ≤ k → 0 ≤ V k ∧ V k ≤ P.ceiling*k^P.d)
    (hk : P.a ≤ k) :
    V k = P.V g k := by
  have recn (n : ℕ) :
      V k - P.V g k = P.δ^n * (V (g^[n] k) - P.V g (g^[n] k)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih,Function.iterate_succ_apply',pow_succ]
      have ht := (hg.path hk n).1
      rw [recu _ ht,hg.recursion ht,flow]
      ring
  have up (n : ℕ) :
      |V k - P.V g k| ≤ (P.δ*P.R^P.d)^n*(P.ceiling*k^P.d) := by
    rw [recn n,abs_mul,abs_of_nonneg (pow_nonneg P.delta_pos.le _)]
    have ht := hg.path hk n
    have hz := P.floor_nonneg.trans hk
    have a := Real.rpow_le_rpow (P.floor_nonneg.trans ht.1) ht.2 P.d_pos.le
    have hstep : |V (g^[n] k)-P.V g (g^[n] k)| ≤ P.ceiling*(g^[n] k)^P.d := by
      apply abs_sub_le_iff.mpr
      have hv := bound _ ht.1
      exact ⟨(sub_le_self _ (hg.V_nonneg ht.1)).trans hv.2,
        (sub_le_self _ hv.1).trans (hg.V_le ht.1)⟩
    calc
      _ ≤ P.δ^n*(P.ceiling*(P.R^n*k)^P.d) :=
        mul_le_mul_of_nonneg_left (hstep.trans
          (mul_le_mul_of_nonneg_left a P.ceiling_pos.le)) (pow_nonneg P.delta_pos.le _)
      _ = _ := by
        rw [Real.mul_rpow (pow_nonneg P.return_pos.le _) hz,
          ← Real.rpow_pow_comm P.return_pos.le, mul_pow]
        ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg P.delta_pos.le (Real.rpow_nonneg P.return_pos.le P.d)) P.finite).mul_const
      (P.ceiling*k^P.d)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall up)))

lemma as_equilibrium (hg : P.Feasible g)
    (recu : ∀ k, P.a ≤ k → V k = (P.R*k-g k)^P.d+P.δ*V (g k))
    (bound : ∀ k, P.a ≤ k → 0 ≤ V k ∧ V k ≤ P.ceiling*k^P.d)
    (opt : ∀ k, P.a ≤ k → ∀ y, P.a ≤ y → y ≤ P.R*k → P.score V k y ≤ P.score V k (g k)) :
    P.Equilibrium g := by
  refine ⟨hg,?_⟩
  intro k hk y hy hyk
  rw [P.actual_eq,P.actual_eq,←value_unique hg recu bound hy,←value_unique hg recu bound (hg _ hk).1]
  unfold utility
  rw [←mul_div_assoc,←add_div,←mul_div_assoc,←add_div]
  exact (div_le_div_iff_of_pos_right P.d_pos).mpr (opt _ hk _ hy hyk)

/-- A positive balance has a paid gain from increasing strictly when it
could instead hold once. -/
lemma strict_value (h : P.TailLaw (Ici b) g V) :
    (P.R*b-b)^P.d + P.δ*V b < V b := by
  have hs := h.rise b (mem_Ici.mpr le_rfl)
  have hc := h.budget b (mem_Ici.mpr le_rfl)
  have htb : b ≤ P.R*b := hs.le.trans hc
  have hw := h.optimal b (mem_Ici.mpr le_rfl) b (mem_Ici.mpr le_rfl) htb
  unfold score at hw
  have hcost := Real.rpow_lt_rpow (sub_nonneg.mpr hc) (sub_lt_sub_left hs (P.R*b)) P.d_pos
  have hv : V b < V (g b) := by
    apply lt_of_mul_lt_mul_left _ P.η_pos.le
    linarith only [hcost,hw]
  linarith only [h.recu b (mem_Ici.mpr le_rfl),hw,mul_lt_mul_of_pos_left hv (sub_pos.mpr P.η_lt)]

lemma initial_cap (P : Market) {y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) (ha : y ≤ P.R*k)
    (hc : 0 ≤ V y ∧ V y ≤ P.ceiling * y^P.d) :
    0 ≤ (P.R*k-y)^P.d+P.δ*V y ∧ (P.R*k-y)^P.d+P.δ*V y ≤ P.ceiling*k^P.d := by
  have hp := Real.rpow_nonneg (sub_nonneg.mpr ha) P.d
  refine ⟨add_nonneg hp (mul_nonneg P.delta_pos.le hc.1),?_⟩
  have h1 := Real.rpow_le_rpow (sub_nonneg.mpr ha) (sub_le_self _ hy) P.d_pos.le
  have h2 := hc.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy ha P.d_pos.le)
    P.ceiling_pos.le)
  have id : (1-P.δ*P.R^P.d)*P.ceiling = P.R^P.d := by
    unfold ceiling
    rw [← mul_assoc,mul_inv_cancel₀ (sub_pos.mpr (show P.δ*P.R^P.d<1 from P.finite)).ne', one_mul]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 P.delta_pos.le)).trans_eq ?_
  rw [Real.mul_rpow P.return_pos.le hk]
  linarith only [congrArg (fun z => z*k^P.d) id]

end Extension
end GlobalStrictSaving.Market

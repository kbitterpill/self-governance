import DrawData

/-!
Removal of the no-increase restriction below the benchmark, for a
positive wealth floor. The current payoff has an affine upper bound on
each upper interval. One more generation of the restricted rule shrinks
a nonnegative error in that bound by at least the discount factor.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace DrawFree

variable {P : Market} {g V : ℝ → ℝ} {k t S : ℝ}

/-- Price one extra unit of consumption at the holding action. -/
private def price (P : Market) (k : ℝ) := P.d*(P.B*k)^(-P.γ)

private lemma price_pos (P : Market) (hk : 0 < k) : 0 < price P k :=
  mul_pos P.d_pos (Real.rpow_pos_of_pos (mul_pos P.B_pos hk) _)

private lemma tangent (P : Market) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b^P.d ≤ a^P.d + P.d*a^(-P.γ)*(b-a) := by
  have he : P.d+P.γ = 1 := sub_add_cancel _ _
  have hm := Real.geom_mean_le_arith_mean2_weighted
    P.d_pos.le P.gamma_pos.le hb ha.le he
  have hd : a^P.d = a^(-P.γ)*a := by
    rw [show P.d = -P.γ+1 by linarith, Real.rpow_add ha, Real.rpow_one]
  calc
    _ = b^P.d*a^P.γ*a^(-P.γ) := by
      rw [mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (P.d*b+P.γ*a)*a^(-P.γ) :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_pos_of_pos ha _).le
    _ = _ := by rw [hd, show P.γ = 1-P.d by linarith]; ring

private lemma current (h : P.Draw (Ici P.a) g V) (hk : P.a ≤ k) :
    (1-P.δ+P.η)*V k ≤ P.score V k (g k) ∧ P.score V k (g k) ≤ V k := by
  have hy := h.inside k hk
  have hv := h.val_mono (fun _ hz => P.floor_nonneg.trans hz) hy hk (h.down k hk)
  have hy0 := (h.bound _ hy).1
  have he : P.score V k (g k) = V k - (P.δ-P.η)*V (g k) := by
    rw [score,h.recu k hk]
    ring
  rw [he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr P.η_lt.le)]
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr P.η_lt.le) hy0)

/-- A bound on current payoff at a higher state yields a bound on the
price of its continuation. The old error enters with coefficient at
most δ since η ≤ δ(1-δ+η). -/
private lemma credit (low : P.η*P.B < 1-P.δ) (pos : 0 < P.a)
    (h : P.Draw (Ici P.a) g V) (hk : P.a ≤ k) (ht : k ≤ t) (hS : 0 ≤ S)
    (hu : P.score V t (g t) ≤ P.score V k (g k) + price P k*P.R*(t-k) + S) :
    P.η*V t ≤ P.score V k (g k) - (P.B*k)^P.d + price P k*(t-k) + P.δ*S := by
  have h₁ := (current h (hk.trans ht)).1.trans hu
  have h₂ : (1-P.δ+P.η)*(P.B*k)^P.d ≤ (1-P.δ)*P.score V k (g k) := by
    have hb := mul_le_mul_of_nonneg_left (h.benchmark k hk) P.gap.le
    unfold holdNow at hb
    linarith only [hb, congrArg (fun z => P.η*z) (P.hold_id k)]
  have h₃ : P.η * P.R ≤ 1-P.δ+P.η := by
    unfold B at low
    linarith only [low]
  have h₄ : P.η ≤ (1-P.δ+P.η)*P.δ := by
    linarith only [mul_nonneg P.gap.le (sub_nonneg.mpr P.η_lt.le)]
  have hp := mul_nonneg (price_pos P (pos.trans_le hk)).le (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ (add_pos P.gap P.η_pos)
  linarith only [mul_le_mul_of_nonneg_left h₁ P.η_pos.le,h₂,
    mul_le_mul_of_nonneg_right h₃ hp,mul_le_mul_of_nonneg_right h₄ hS]


/-- If a richer state chooses an action available to k, its immediate
consumption gain is bounded by the tangent price at k. -/
private lemma earlier_action (pos : 0 < P.a) (h : P.Draw (Ici P.a) g V)
    (hk : P.a ≤ k) (ht : k ≤ t) (hy : g t ≤ k) :
    P.score V t (g t) ≤ P.score V k (g k) + price P k*P.R*(t-k) := by
  have hb := mul_pos P.B_pos (pos.trans_le hk)
  have hcost : P.B*k ≤ P.R*k-g t := by
    unfold B
    linarith only [hy]
  have hpos := hb.trans_le hcost
  have hpos' := hpos.le.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ht P.return_pos.le) (g t))
  have he := tangent P hpos hpos'
  rw [show P.R*t-g t-(P.R*k-g t)=P.R*(t-k) by ring] at he
  have hs : P.d*(P.R*k-g t)^(-P.γ) ≤ price P k :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb hcost (neg_nonpos.mpr P.gamma_pos.le)) P.d_pos.le
  have hi := h.optimal k hk (g t) (h.inside t (hk.trans ht)) hy
  unfold score at hi ⊢
  linarith only [hi,he,mul_le_mul_of_nonneg_right hs
    (mul_nonneg P.return_pos.le (sub_nonneg.mpr ht))]

/-- For a proposed action y at or above k, charge for the extra units
of wealth at the same tangent price as in the continuation bound. -/
private lemma later_action (low : P.η*P.B < 1-P.δ) (pos : 0 < P.a)
    (h : P.Draw (Ici P.a) g V) (hk : P.a ≤ k) {y : ℝ} (hy : k ≤ y)
    (hyt : y ≤ P.R*t) (hS : 0 ≤ S)
    (hu : P.score V y (g y) ≤ P.score V k (g k) + price P k*P.R*(y-k) + S) :
    P.score V t y ≤ P.score V k (g k) + price P k*P.R*(t-k) + P.δ*S := by
  have hc := credit low pos h hk hy hS hu
  have he := tangent P (mul_pos P.B_pos (pos.trans_le hk)) (sub_nonneg.mpr hyt)
  rw [show P.R*t-y-P.B*k=P.R*(t-k)-(y-k) by unfold B; ring] at he
  change _ ≤ _ + price P k*_ at he
  rw [score]
  linarith only [hc,he]

/-- Iterate the error estimate on the compact interval [k,t]. The
discounted consumption bound supplies a common initial error. -/
private lemma envelope (low : P.η*P.B < 1-P.δ) (pos : 0 < P.a)
    (h : P.Draw (Ici P.a) g V) (hk : P.a ≤ k) (ht : k ≤ t) :
    P.score V t (g t) ≤ P.score V k (g k) + price P k*P.R*(t-k) := by
  let C := P.ceiling*t^P.d
  have hC := mul_pos P.ceiling_pos
    (Real.rpow_pos_of_pos ((pos.trans_le hk).trans_le ht) P.d)
  have decay (n : ℕ) (u : ℝ) (hu : k ≤ u) (hut : u ≤ t) :
      P.score V u (g u) ≤ P.score V k (g k) + price P k*P.R*(u-k)+P.δ^n*C := by
    induction n generalizing u with
    | zero =>
      have h0 : 0 ≤ P.score V k (g k) :=
        (mul_nonneg (add_pos P.gap P.η_pos).le (h.bound _ hk).1).trans (current h hk).1
      have hs := mul_nonneg (mul_pos (price_pos P (pos.trans_le hk)) P.return_pos).le
        (sub_nonneg.mpr hu)
      have hp := (current h (hk.trans hu)).2.trans (h.bound u (hk.trans hu)).2
      have hv : P.score V u (g u) ≤ C :=
        hp.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (P.floor_nonneg.trans (hk.trans hu)) hut P.d_pos.le)
          P.ceiling_pos.le)
      rw [pow_zero,one_mul]
      exact hv.trans (le_add_of_nonneg_left (add_nonneg h0 hs))
    | succ n ih =>
      rcases le_total (g u) k with hy|hy
      · exact (earlier_action pos h hk hu hy).trans
          (le_add_of_nonneg_right (mul_nonneg (pow_nonneg P.delta_pos.le _) hC.le))
      · have hd := h.down u (hk.trans hu)
        rw [pow_succ',mul_assoc P.δ]
        exact later_action low pos h hk hy (hd.trans (P.keep_feasible (hk.trans hu)))
          (mul_nonneg (pow_nonneg P.delta_pos.le _) hC.le) (ih (g u) hy (hd.trans hut))
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one P.delta_pos.le P.delta_lt).mul_const C
  rw [zero_mul] at lim
  apply sub_nonpos.mp
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n => sub_le_iff_le_add'.mpr (decay n t ht le_rfl)

end DrawFree

/-- Removing the restriction y ≤ k introduces no profitable deviations.
The recursive continuation agrees with the actual discounted sum. -/
theorem unrestrict {P : Market} {g V : ℝ → ℝ} (low : P.η*P.B < 1-P.δ)
    (pos : 0 < P.a) (h : P.Draw (Set.Ici P.a) g V) : P.Equilibrium g := by
  have hg : P.Feasible g :=
    fun k hk => ⟨h.inside k hk, (h.down k hk).trans (P.keep_feasible hk)⟩
  apply Extension.as_equilibrium hg h.recu h.bound
  intro k hk y hy hky
  rcases le_total y k with he|he
  · exact h.optimal k hk y hy he
  · have hb := DrawFree.envelope low pos h hk he
    have hh := DrawFree.later_action low pos h hk he hky (S:=0) le_rfl
      (by simpa only [add_zero] using hb)
    simpa only [sub_self, mul_zero, add_zero] using hh

#print axioms unrestrict
end GlobalStrictSaving.Market

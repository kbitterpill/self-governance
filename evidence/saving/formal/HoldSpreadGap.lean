import HoldSpreadPower

/-!
At the benchmark the current payoff premium over holding is nonnegative,
and increases weakly with wealth. The proof compares finite increments,
without an envelope derivative or any assumption of positive spending.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market.HoldSpread

variable {P : Market} {g : ℝ → ℝ} {k x y : ℝ}

def excess (P : Market) (g : ℝ → ℝ) (x : ℝ) := P.W g x - P.holdNow x
def factor (P : Market) := (1-P.δ)/(P.δ-P.η)

lemma factor_pos (P : Market) : 0 < factor P :=
  div_pos P.gap (sub_pos.mpr P.η_lt)

lemma not_below (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hk : P.a ≤ k) (hp : 0 < k) : k ≤ g k := by
  apply no_drop_at_benchmark e _ hk hp
  have hi : P.B = (1-P.δ)/P.η := (eq_div_iff P.η_pos.ne').mpr (by rw [mul_comm, eq])
  rw [← show P.η = P.β*P.δ from rfl,← hi]
  unfold B
  ring

lemma hold_value_id (e : P.Equilibrium g) (hk : P.a ≤ k) (hh : g k = k) :
    P.V g k = P.hold k := by
  have hr := e.feasible.recursion hk
  unfold flow at hr
  rw [hh,P.hold_eq] at hr
  apply mul_left_cancel₀ P.gap.ne'
  rw [P.hold_id]
  linarith only [hr]

lemma hold_payoff (e : P.Equilibrium g) (hk : P.a ≤ k) (hh : g k = k) :
    P.W g k = P.holdNow k := by
  unfold W flow holdNow
  rw [hh, P.hold_eq, hold_value_id e hk hh]

lemma hold_zero (e : P.Equilibrium g) (hk : P.a ≤ k) (hh : g k = k) :
    excess P g k = 0 := sub_eq_zero.mpr (hold_payoff e hk hh)

lemma nonnegative (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hk : P.a ≤ k) (hp : 0 < k) : 0 ≤ excess P g k := by
  have hv := e.value_if_save hk (not_below e eq hk hp)
  have hw := e.ic hk hk (P.keep_feasible hk)
  rw [P.hold_eq] at hw
  exact sub_nonneg.mpr ((add_le_add_right (mul_le_mul_of_nonneg_left hv P.η_pos.le) _).trans hw)

/-- The holding comparison prices the current consumption shortfall. -/
lemma consumption_cost (e : P.Equilibrium g) (hk : P.a ≤ k) :
    (P.B*k)^P.d - P.flow g k ≤ factor P * excess P g k := by
  have hw := e.ic hk hk (P.keep_feasible hk)
  rw [P.hold_eq] at hw
  have hV : P.δ * P.W g k = P.η * P.V g k + (P.δ-P.η)*P.flow g k := by
    unfold W
    rw [e.feasible.recursion hk]
    ring
  have hH : P.δ * P.holdNow k = P.η * P.hold k + (P.δ-P.η)*(P.B*k)^P.d := by
    unfold holdNow
    linarith only [congrArg (fun t => P.η*t) (P.hold_id k)]
  have he : P.η * (P.V g k - P.hold k) ≤ excess P g k := by
    unfold excess holdNow
    linarith only [hw]
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr P.η_lt)]
  unfold excess at he ⊢
  linarith only [hV,hH,he]

lemma zero_hold (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hk : P.a ≤ k) (hp : 0 < k) (hz : excess P g k ≤ 0) : g k = k := by
  have h := not_below e eq hk hp
  by_contra hn
  have hs := h.lt_of_ne (Ne.symm hn)
  have hh : P.R*k-g k < P.B*k := by rw [← P.hold_eq]; exact sub_lt_sub_left hs _
  have ht := Real.rpow_lt_rpow (sub_nonneg.mpr (e.feasible k hk).2) hh P.d_pos
  have hc := (consumption_cost e hk).trans (mul_nonpos_of_nonneg_of_nonpos (factor_pos P).le hz)
  exact ht.not_ge (sub_nonpos.mp hc)

lemma base_eq (eq : P.η*P.B = 1-P.δ) (x : ℝ) :
    P.B * P.holdNow x = P.R * (P.B*x)^P.d := by
  have he : P.η*P.B*P.hold x = (P.B*x)^P.d := by rw [eq,P.hold_id]
  have hR : P.R = P.B + 1 := by unfold B;ring
  unfold holdNow
  rw [hR]
  linarith only [he]

lemma lower_base (eq : P.η*P.B = 1-P.δ) (hx : 0 < x) (hy : 0 < y) :
    slopeU P (P.B*y) * P.R*(y-x) ≤ P.holdNow y - P.holdNow x := by
  have h := tangent P (mul_pos P.B_pos hy) (mul_pos P.B_pos hx).le
  apply le_of_mul_le_mul_left _ P.B_pos
  rw [mul_sub P.B (P.holdNow y), base_eq eq, base_eq eq]
  linarith only [mul_le_mul_of_nonneg_left h P.return_pos.le]

lemma upper_base (eq : P.η*P.B = 1-P.δ) (hx : 0 < x) (hy : 0 < y) :
    P.holdNow y - P.holdNow x ≤ slopeU P (P.B*x) * P.R*(y-x) := by
  have h := lower_base eq hy hx
  linarith only [h]

/-- At y repeat the action prescribed at x. The resulting gain is
bounded below even if consumption at x is zero. -/
lemma lower_increment (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hax : P.a ≤ x) (hx : 0 < x) (hxy : x < y) :
    slopeU P (P.B*x+P.R*(y-x)) * P.R*(y-x) ≤ P.W g y - P.W g x := by
  have hf := e.feasible x hax
  have hfe : g x < P.R*y := hf.2.trans_lt (mul_lt_mul_of_pos_left hxy P.return_pos)
  have hcap : P.R*y-g x ≤ P.B*x+P.R*(y-x) := by
    rw [← P.hold_eq]
    linarith only [not_below e eq hax hx]
  have hpow := tangent P (sub_pos.mpr hfe) (sub_nonneg.mpr hf.2)
  have hstep := e.ic (hax.trans hxy.le) hf.1 hfe.le
  have hm := mul_le_mul_of_nonneg_right (decreasing P (sub_pos.mpr hfe) hcap)
    (mul_pos P.return_pos (sub_pos.mpr hxy)).le
  change _ ≤ P.W g y - ((P.R*x-g x)^P.d + P.η*P.V g (g x))
  linarith only [hpow,hstep,hm]

/-- The premium over the benchmark is nondecreasing on positive balances. -/
lemma monotone_excess (e : P.Equilibrium g) (eq : P.η*P.B = 1-P.δ)
    (hk : P.a ≤ k) (hp : 0 < k) (hky : k ≤ y) : excess P g k ≤ excess P g y := by
  let ρ := P.B*k
  have hr : 0 < ρ := mul_pos P.B_pos hp
  have h := subdivide (fun t => -(ρ * excess P g t)) (L:=0) (C:=P.R^2*slopeU P ρ)
    hky (by
      intro u v hu huv _
      have h₁ := lower_increment e eq (hk.trans hu) (hp.trans_le hu) huv
      have h₂ := upper_base eq (hp.trans_le hu) ((hp.trans_le hu).trans huv)
      have h₃ := variation P hr (mul_le_mul_of_nonneg_left hu P.B_pos.le)
        (le_add_of_nonneg_right (mul_pos P.return_pos (sub_pos.mpr huv)).le)
      have h₄ := decreasing P hr
        ((mul_le_mul_of_nonneg_left hu P.B_pos.le).trans
          (le_add_of_nonneg_right (mul_pos P.return_pos (sub_pos.mpr huv)).le))
      have h₅ := mul_le_mul_of_nonneg_right h₄ (mul_pos P.return_pos (sub_pos.mpr huv)).le
      have hs := mul_le_mul_of_nonneg_right
        (show ρ*(slopeU P (P.B*u)-slopeU P (P.B*u+P.R*(v-u))) ≤
          slopeU P ρ*(P.R*(v-u)) by linarith only [h₃,h₅])
        (mul_pos P.return_pos (sub_pos.mpr huv)).le
      unfold excess
      linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_left h₂ hr.le,hs])
  exact le_of_mul_le_mul_left (by linarith only [h]) hr

end GlobalStrictSaving.Market.HoldSpread

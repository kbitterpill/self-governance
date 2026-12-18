import StrictSaving
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.Slope

/-!
# Strict saving in the high-return stationary game

The definition uses the unscaled CRRA utility and the infinite sum generated
by the policy itself. There is no supplied continuation value, monotonicity,
interiority, tail condition, transversality or regularity assumption.
The proof first establishes convergence and then multiplies values by 1 - γ.
-/

open Set Filter Topology
noncomputable section

namespace GlobalStrictSaving

structure Market where
  R : ℝ
  β : ℝ
  δ : ℝ
  γ : ℝ
  a : ℝ
  floor_nonneg : 0 ≤ a
  return_gt : 1 < R
  beta_pos : 0 < β
  beta_lt : β < 1
  delta_pos : 0 < δ
  delta_lt : δ < 1
  gamma_pos : 0 < γ
  gamma_lt : γ < 1
  finite : δ * R ^ (1-γ) < 1

namespace Market

variable (P : Market)

def d := 1 - P.γ
def B := P.R - 1
def η := P.β * P.δ
def High : Prop := 1 + (1 - P.δ) / (P.β * P.δ) < P.R

/-- The utility at zero is zero since 1 - γ is positive. -/
def utility (c : ℝ) : ℝ := c ^ P.d / P.d

def Feasible (g : ℝ → ℝ) : Prop :=
  ∀ k, P.a ≤ k → P.a ≤ g k ∧ g k ≤ P.R*k

def actual (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∑' n : ℕ, P.δ^n * P.utility (P.R*g^[n] k - g (g^[n] k))

/-- All balances and all deviations in the closed budget interval. -/
structure Equilibrium (g : ℝ → ℝ) : Prop where
  feasible : P.Feasible g
  optimal : ∀ k, P.a ≤ k → ∀ y, P.a ≤ y → y ≤ P.R*k →
    P.utility (P.R*k-y) + P.β*P.δ*P.actual g y ≤
    P.utility (P.R*k-g k) + P.β*P.δ*P.actual g (g k)

lemma return_pos : 0 < P.R := zero_lt_one.trans P.return_gt
lemma B_pos : 0 < P.B := sub_pos.mpr P.return_gt
lemma d_pos : 0 < P.d := sub_pos.mpr P.gamma_lt
lemma d_lt : P.d < 1 := sub_lt_self 1 P.gamma_pos
lemma η_pos : 0 < P.η := mul_pos P.beta_pos P.delta_pos
lemma η_lt : P.η < P.δ := mul_lt_of_lt_one_left P.delta_pos P.beta_lt
lemma gap : 0 < 1 - P.δ := sub_pos.mpr P.delta_lt

lemma high_iff : P.High ↔ 1 - P.δ < P.η * P.B := by
  change 1 + (1-P.δ) / P.η < P.R ↔ _
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ P.η_pos, mul_comm]
  rfl

lemma keep_feasible {k : ℝ} (hk : P.a ≤ k) : k ≤ P.R*k := by
  simpa using mul_le_mul_of_nonneg_right P.return_gt.le (P.floor_nonneg.trans hk)

def flow (g : ℝ → ℝ) (k : ℝ) : ℝ := (P.R*k - g k) ^ P.d

def V (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∑' n : ℕ, P.δ^n * P.flow g (g^[n] k)

def W (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  P.flow g k + P.η * P.V g (g k)

def ceiling : ℝ := (1 - P.δ*P.R^P.d)⁻¹ * P.R^P.d

lemma ceiling_pos : 0 < P.ceiling :=
  mul_pos (inv_pos.mpr (sub_pos.mpr P.finite)) (Real.rpow_pos_of_pos P.return_pos _)

variable {P} {g : ℝ → ℝ}

namespace Feasible

lemma path (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) (n : ℕ) :
    P.a ≤ g^[n] k ∧ g^[n] k ≤ P.R^n*k := by
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact ⟨(h _ ih.1).1, (h _ ih.1).2.trans
      (mul_le_mul_of_nonneg_left ih.2 P.return_pos.le)⟩

lemma term_nonneg (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) (n : ℕ) :
    0 ≤ P.δ^n * P.flow g (g^[n] k) :=
  mul_nonneg (pow_nonneg P.delta_pos.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr (h _ (h.path hk n).1).2) _)

lemma term_bound (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) (n : ℕ) :
    P.δ^n * P.flow g (g^[n] k) ≤ (P.δ*P.R^P.d)^n * (P.R^P.d*k^P.d) := by
  have hb := h.path hk n
  have hf := h _ hb.1
  have hr := P.return_pos.le
  have hc : P.R*g^[n] k - g (g^[n] k) ≤ P.R^n*(P.R*k) := by
    calc
      _ ≤ P.R*g^[n] k := sub_le_self _ (P.floor_nonneg.trans hf.1)
      _ ≤ P.R*(P.R^n*k) := mul_le_mul_of_nonneg_left hb.2 hr
      _ = _ := by ring
  have he := Real.rpow_le_rpow (sub_nonneg.mpr hf.2) hc P.d_pos.le
  have hk0 := P.floor_nonneg.trans hk
  rw [Real.mul_rpow (pow_nonneg hr _) (mul_nonneg hr hk0), ← Real.rpow_pow_comm hr,
    Real.mul_rpow hr hk0] at he
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg P.delta_pos.le _)

/-- The bound includes the zero state if the floor is zero. -/
lemma majorant {k : ℝ} (P : Market) :
    HasSum (fun n : ℕ => (P.δ*P.R^P.d)^n * (P.R^P.d*k^P.d)) (P.ceiling*k^P.d) := by
  have ht := hasSum_geometric_of_lt_one
    (mul_nonneg P.delta_pos.le (Real.rpow_nonneg P.return_pos.le P.d)) P.finite
  unfold ceiling
  rw [mul_assoc]
  exact ht.mul_right _

lemma converges (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) :
    HasSum (fun n : ℕ => P.δ^n * P.flow g (g^[n] k)) (P.V g k) :=
  (Summable.of_nonneg_of_le (h.term_nonneg hk) (h.term_bound hk)
    (majorant P).summable).hasSum

lemma V_nonneg (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) : 0 ≤ P.V g k :=
  HasSum.nonneg (h.term_nonneg hk) (h.converges hk)

lemma V_le (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) : P.V g k ≤ P.ceiling*k^P.d :=
  hasSum_le (h.term_bound hk) (h.converges hk) (majorant P)

lemma recursion (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) :
    P.V g k = P.flow g k + P.δ * P.V g (g k) := by
  have htail := (hasSum_nat_add_iff' 1).mpr (h.converges hk)
  simp only [Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero_apply] at htail
  have he : P.V g k - P.flow g k = P.δ * P.V g (g k) := by
    apply htail.unique
    apply ((h.converges (h _ hk).1).mul_left P.δ).congr_fun
    intro n
    rw [Function.iterate_succ_apply, pow_succ']
    ring
  exact (sub_eq_iff_eq_add'.mp he)

lemma accounting (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) :
    P.W g k = P.β * P.V g k + (1-P.β) * P.flow g k := by
  unfold W η
  rw [h.recursion hk]
  ring

end Feasible

lemma actual_eq (P : Market) (g : ℝ → ℝ) (k : ℝ) : P.actual g k = P.V g k / P.d := by
  unfold actual utility V flow
  simp only [← mul_div_assoc, tsum_div_const]

lemma actual_converges (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) :
    HasSum (fun n : ℕ => P.δ^n * P.utility (P.R*g^[n] k - g (g^[n] k))) (P.actual g k) := by
  rw [P.actual_eq]
  simp only [utility, ← mul_div_assoc]
  exact (h.converges hk).div_const P.d

namespace Equilibrium

lemma ic (e : P.Equilibrium g) {k y : ℝ} (hk : P.a ≤ k) (hy : P.a ≤ y)
    (hky : y ≤ P.R*k) :
    (P.R*k-y)^P.d + P.η * P.V g y ≤ P.W g k := by
  have ht := e.optimal k hk y hy hky
  rw [P.actual_eq, P.actual_eq] at ht
  unfold utility at ht
  rw [← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div] at ht
  exact (div_le_div_iff_of_pos_right P.d_pos).mp ht

end Equilibrium

/-! ## Ordered actions and the upper bound at a weak fall -/

private lemma strict_cross {d x u v : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hx : 0 ≤ x) (hu : 0 < u) (hv : 0 < v) :
    x^d + (x+u+v)^d < (x+u)^d + (x+v)^d := by
  let a := u/(u+v)
  let b := v/(u+v)
  have hs : 0 < u+v := by linarith
  have ha : 0 < a := div_pos hu hs
  have hb : 0 < b := div_pos hv hs
  have hab : a+b=1 := by unfold a b; field_simp
  have hxy : x ≠ x+u+v := by linarith
  have hy : 0 ≤ x+u+v := by linarith
  have hu' : a*x+b*(x+u+v) = x+v := by unfold a b; field_simp; ring
  have hv' : b*x+a*(x+u+v) = x+u := by unfold a b; field_simp; ring
  have hc := (Real.strictConcaveOn_rpow hd hd1).2
    (show x ∈ Ici (0:ℝ) from hx) (show x+u+v ∈ Ici (0:ℝ) from hy) hxy
  have h₁ := hc ha hb hab
  have h₂ := hc hb ha (by linarith)
  simp only [smul_eq_mul, hu', hv'] at h₁ h₂
  have he : (a*x^d+b*(x+u+v)^d)+(b*x^d+a*(x+u+v)^d) = x^d+(x+u+v)^d := by
    calc
      _ = (a+b)*(x^d+(x+u+v)^d) := by ring
      _ = _ := by rw [hab, one_mul]
  linarith only [h₁, h₂, he]

lemma Equilibrium.ordered (e : P.Equilibrium g) {k l : ℝ}
    (hk : P.a ≤ k) (hkl : k ≤ l) : g k ≤ g l := by
  rcases hkl.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! h
  have hl := hk.trans hlt.le
  have hk' := e.feasible _ hk
  have hl' := e.feasible _ hl
  have hkdev := e.ic hk hl'.1 (h.le.trans hk'.2)
  have hldev := e.ic hl hk'.1
    (hk'.2.trans (mul_le_mul_of_nonneg_left hlt.le P.return_pos.le))
  have hc := strict_cross P.d_pos P.d_lt (sub_nonneg.mpr hk'.2)
    (sub_pos.mpr h) (mul_pos P.return_pos (sub_pos.mpr hlt))
  rw [show P.R*k-g k+(g k-g l)+P.R*(l-k)=P.R*l-g l by ring,
      show P.R*k-g k+(g k-g l)=P.R*k-g l by ring,
      show P.R*k-g k+P.R*(l-k)=P.R*l-g k by ring] at hc
  unfold W flow at hkdev hldev
  linarith only [hc,hkdev,hldev]

def hold (P : Market) (k : ℝ) := (P.B*k)^P.d / (1-P.δ)
def holdNow (P : Market) (k : ℝ) := (P.B*k)^P.d + P.η * P.hold k

lemma hold_id (P : Market) (k : ℝ) : (1-P.δ) * P.hold k = (P.B*k)^P.d := by
  exact mul_div_cancel₀ _ P.gap.ne'

lemma hold_eq (P : Market) (k : ℝ) : P.R*k-k=P.B*k := by unfold B; ring

/-- Concavity at weights (R-1)/R and 1/R. A single comparison works for
both the current discount βδ and the continuation discount δ. -/
private lemma hold_dominates {k y ρ : ℝ} (hy : 0 ≤ y) (hyk : y ≤ k)
    (hr : 1-P.δ ≤ ρ*P.B) :
    (P.R*k-y)^P.d + ρ * P.hold y ≤ (P.B*k)^P.d + ρ * P.hold k := by
  have hk := hy.trans hyk
  have hR := P.return_pos
  have hB := P.B_pos
  have hc : 0 ≤ P.R*k-y :=
    sub_nonneg.mpr (hyk.trans (by simpa using mul_le_mul_of_nonneg_right P.return_gt.le hk))
  have ha : 0 ≤ P.B/P.R := (div_pos hB hR).le
  have hb : 0 ≤ 1/P.R := (div_pos one_pos hR).le
  have hab : P.B/P.R + 1/P.R = 1 := by rw [← add_div]; unfold B; field_simp; ring
  have cent : P.B/P.R*(P.R*k-y)+1/P.R*(P.B*y)=P.B*k := by field_simp; ring
  have hj := (Real.concaveOn_rpow P.d_pos.le P.d_lt.le).2
    (show P.R*k-y ∈ Ici (0:ℝ) from hc)
    (show P.B*y ∈ Ici (0:ℝ) from mul_nonneg hB.le hy) ha hb hab
  simp only [smul_eq_mul, cent] at hj
  have hj' : P.B*(P.R*k-y)^P.d + (P.B*y)^P.d ≤ P.R*(P.B*k)^P.d := by
    field_simp at hj
    exact hj
  have hm : P.hold y ≤ P.hold k := by
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hB.le hy)
        (mul_le_mul_of_nonneg_left hyk hB.le) P.d_pos.le) P.gap.le
  have hu := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hm)
  apply le_of_mul_le_mul_left _ hB
  have hu' : (P.B*k)^P.d-(P.B*y)^P.d ≤ ρ*P.B*(P.hold k-P.hold y) := by
    rw [mul_sub, P.hold_id, P.hold_id] at hu
    exact hu
  have hr' : P.R = P.B+1 := by unfold B; ring
  rw [show P.R*(P.B*k)^P.d = (P.B+1)*(P.B*k)^P.d from
      congrArg (fun x => x*(P.B*k)^P.d) hr'] at hj'
  linarith only [hu',hj']

namespace Equilibrium

/-- An n-step comparison. The remaining payoff is bounded by a geometric
term at the original balance because the successor also weakly dissaves. -/
private lemma gap_bound (e : P.Equilibrium g) (hh : P.High) (n : ℕ)
    {k : ℝ} (hk : P.a ≤ k) (hfall : g k ≤ k) :
    P.V g k - P.hold k ≤ P.δ^n * (P.ceiling * k^P.d) := by
  induction n generalizing k with
  | zero =>
    have hh0 : 0 ≤ P.hold k := div_nonneg
      (Real.rpow_nonneg (mul_nonneg P.B_pos.le (P.floor_nonneg.trans hk)) _) P.gap.le
    rw [pow_zero, one_mul]
    exact (sub_le_self _ hh0).trans (e.feasible.V_le hk)
  | succ n ih =>
    have hg := (e.feasible _ hk).1
    have hg0 := P.floor_nonneg.trans hg
    have hnext := e.ordered hg hfall
    have hdisc := ((P.high_iff.mp hh).trans
      (mul_lt_mul_of_pos_right P.η_lt P.B_pos)).le
    have hu := hold_dominates (P:=P) hg0 hfall hdisc
    have hstep : P.V g k - P.hold k ≤ P.δ*(P.V g (g k)-P.hold (g k)) := by
      have hr := e.feasible.recursion hk
      unfold flow at hr
      linarith only [hu, hr, P.hold_id k]
    have hmono := Real.rpow_le_rpow hg0 hfall P.d_pos.le
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left
      ((ih hg hnext).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono P.ceiling_pos.le) (pow_nonneg P.delta_pos.le n)))
      P.delta_pos.le)

lemma value_if_fall (e : P.Equilibrium g) (hh : P.High) {k : ℝ}
    (hk : P.a ≤ k) (hfall : g k ≤ k) : P.V g k ≤ P.hold k := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one P.delta_pos.le P.delta_lt).mul_const
    (P.ceiling*k^P.d)
  rw [zero_mul] at ht
  exact sub_nonpos.mp (ge_of_tendsto ht (Eventually.of_forall
    (fun n => e.gap_bound hh n hk hfall)))

lemma payoff_if_fall (e : P.Equilibrium g) (hh : P.High) {k : ℝ}
    (hk : P.a ≤ k) (hfall : g k ≤ k) : P.W g k ≤ P.holdNow k := by
  have hg := (e.feasible _ hk).1
  have hv := e.value_if_fall hh hg (e.ordered hg hfall)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hv P.η_pos.le) _).trans
    (hold_dominates (P:=P) (P.floor_nonneg.trans hg) hfall (P.high_iff.mp hh).le)

/-- If a state does not dissave, the deviation to that same state
guarantees its exponential continuation is at least the hold benchmark. -/
lemma value_if_save (e : P.Equilibrium g) {k : ℝ} (hk : P.a ≤ k)
    (hs : k ≤ g k) : P.hold k ≤ P.V g k := by
  have hi := e.ic hk hk (P.keep_feasible hk)
  rw [P.hold_eq, e.feasible.accounting hk] at hi
  have hpow : P.flow g k ≤ (P.B*k)^P.d :=
    Real.rpow_le_rpow (sub_nonneg.mpr (e.feasible _ hk).2)
      (by rw [← P.hold_eq]; exact sub_le_sub_left hs _) P.d_pos.le
  have hu := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr P.beta_lt.le)
  apply le_of_mul_le_mul_left _ (mul_pos P.beta_pos P.gap)
  unfold η at hi
  have he := congrArg (fun z => P.β*z) (P.hold_id k)
  linarith only [hi,hu,he]

end Equilibrium

/-! ## A common interval of strict improvements upon holding -/

private lemma powers (P : Market) {x : ℝ} (hx : 0 < x) : x^P.d * x^P.γ = x := by
  rw [← Real.rpow_add hx, show P.d + P.γ = 1 by unfold d; ring, Real.rpow_one]

/-- Change the units of a secant so both endpoints are compared with one. -/
private lemma scale_slope (P : Market) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ((x/y)^P.d-1)/(x/y-1) = (x^P.d-y^P.d)*y^P.γ/(x-y) := by
  have hp := Real.rpow_pos_of_pos hy P.d
  have ha : (x/y)^P.d-1 = (x^P.d-y^P.d)/y^P.d := by
    rw [Real.div_rpow hx hy.le, sub_div, div_self hp.ne']
  have hb : x/y-1=(x-y)/y := by rw [sub_div, div_self hy.ne']
  have hc : y/y^P.d=y^P.γ := by
    apply (div_eq_iff hp.ne').mpr
    rw [mul_comm, powers P hy]
  rw [ha, hb, div_div_div_comm, div_div_eq_mul_div, mul_div_assoc, hc,
    ← div_mul_eq_mul_div]

def bonus (P : Market) := P.η * P.B^P.d / (1-P.δ)

private lemma bonus_large (hh : P.High) :
    (1:ℝ)^P.γ < P.bonus * (P.R-1)^P.γ := by
  change (1:ℝ)^P.γ < P.bonus * P.B^P.γ
  unfold bonus
  rw [Real.one_rpow, div_mul_eq_mul_div, mul_assoc, powers P P.B_pos, one_lt_div P.gap]
  exact P.high_iff.mp hh

/-- A finite-difference version of the marginal improvement. The proof
uses strict concavity of the power and never differentiates a policy. -/
private lemma gain {t : ℝ} (ht : 1 < t) (htr : t < P.R)
    (hm : t^P.γ < P.bonus*(P.R-t)^P.γ) :
    P.B^P.d + P.bonus < (P.R-t)^P.d + P.bonus*t^P.d := by
  have hc := sub_pos.mpr htr
  have ht0 := zero_lt_one.trans ht
  have hs := (Real.strictConcaveOn_rpow P.d_pos P.d_lt).slope_anti_adjacent
    (show (1:ℝ)/t ∈ Ici (0:ℝ) from (div_pos one_pos ht0).le)
    (show P.B/(P.R-t) ∈ Ici (0:ℝ) from (div_pos P.B_pos hc).le)
    (show (1:ℝ)/t < 1 by rw [div_lt_one ht0]; exact ht)
    (show 1 < P.B/(P.R-t) by rw [one_lt_div hc]; unfold B; linarith)
  have hright : (1-(1/t)^P.d)/(1-1/t) = (t^P.d-1)*t^P.γ/(t-1) := by
    have he := scale_slope P zero_le_one ht0
    rw [Real.one_rpow] at he
    rw [← neg_sub ((1/t)^P.d) 1, ← neg_sub (1/t) 1, neg_div_neg_eq, he,
      ← neg_sub (t^P.d) 1, ← neg_sub t 1, neg_mul, neg_div_neg_eq]
  simp only [Real.one_rpow] at hs
  rw [scale_slope P P.B_pos.le hc, hright,
    show P.B-(P.R-t)=t-1 by unfold B; ring,
    div_lt_div_iff_of_pos_right (sub_pos.mpr ht)] at hs
  have hu := mul_lt_mul_of_pos_left hm (sub_pos.mpr (Real.one_lt_rpow ht P.d_pos))
  have he : P.B^P.d-(P.R-t)^P.d < (t^P.d-1)*P.bonus := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hc.le P.γ)
    rw [mul_assoc (t^P.d-1)]
    exact hs.trans hu
  linarith only [he]

lemma improvement (hh : P.High) :
    ∃ s : ℝ, 1 < s ∧ s < P.R ∧ ∀ t, 1 < t → t ≤ s →
      P.B^P.d + P.bonus < (P.R-t)^P.d + P.bonus*t^P.d := by
  have h1 := Real.continuous_rpow_const P.gamma_pos.le
  have h2 : Continuous (fun t : ℝ => P.bonus*(P.R-t)^P.γ) :=
    continuous_const.mul (h1.comp (continuous_const.sub continuous_id))
  have he : ∀ᶠ t in 𝓝 (1:ℝ), t^P.γ < P.bonus*(P.R-t)^P.γ :=
    h1.continuousAt.eventually_lt h2.continuousAt (bonus_large hh)
  obtain ⟨r, hr, hh'⟩ := Metric.eventually_nhds_iff.mp he
  let s := 1 + min r P.B / 2
  have hmin := lt_min hr P.B_pos
  have hs : 1 < s := by unfold s; linarith
  have hsr : s < P.R := by
    have hm := min_le_right r P.B
    unfold s
    unfold B at hm ⊢
    linarith only [P.return_gt, hm]
  refine ⟨s, hs, hsr, fun t ht hts => gain ht (hts.trans_lt hsr) (hh' ?_)⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
  unfold s at hts
  linarith [min_le_left r P.B]

private lemma scale_hold (P : Market) {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    P.η * P.hold (t*k) = P.bonus*t^P.d*k^P.d := by
  unfold bonus hold
  rw [Real.mul_rpow P.B_pos.le (mul_nonneg ht hk), Real.mul_rpow ht hk]
  ring

private lemma scale_now (P : Market) {k : ℝ} (hk : 0 ≤ k) :
    P.holdNow k = (P.B^P.d + P.bonus)*k^P.d := by
  have he := scale_hold P hk zero_le_one
  rw [one_mul, Real.one_rpow, mul_one] at he
  unfold holdNow
  rw [he, Real.mul_rpow P.B_pos.le hk, add_mul]

namespace Equilibrium

lemma local_fall (e : P.Equilibrium g) (hh : P.High)
    {k t : ℝ} (hk : P.a ≤ k) (hk0 : 0 < k) (hfall : g k ≤ k)
    (ht : 1 < t) (htr : t < P.R)
    (hg : P.B^P.d + P.bonus < (P.R-t)^P.d + P.bonus*t^P.d) :
    g (t*k) < t*k := by
  by_contra! hs
  have hy : P.a ≤ t*k := hk.trans (by simpa using mul_le_mul_of_nonneg_right ht.le hk0.le)
  have hv := e.value_if_save hy hs
  have hd := e.ic hk hy (mul_le_mul_of_nonneg_right htr.le hk0.le)
  have hb := e.payoff_if_fall hh hk hfall
  have hcap := (add_le_add_right (mul_le_mul_of_nonneg_left hv P.η_pos.le)
    ((P.R*k-t*k)^P.d)).trans (hd.trans hb)
  rw [scale_now P hk0.le, scale_hold P hk0.le (zero_le_one.trans ht.le),
      ← sub_mul, Real.mul_rpow (sub_nonneg.mpr htr.le) hk0.le, ← add_mul] at hcap
  exact (not_lt.mpr hcap) (mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hk0 _))

/-- Each further interval starts at the preceding one's right endpoint. -/
lemma fall_above (e : P.Equilibrium g) (hh : P.High)
    {k : ℝ} (hk : P.a ≤ k) (hk0 : 0 < k) (hfall : g k ≤ k) :
    ∀ y, k < y → g y < y := by
  obtain ⟨s, hs, hsr, hg⟩ := improvement hh
  have hstep : ∀ z, k ≤ z → g z ≤ z → ∀ y, z < y → y ≤ s*z → g y < y := by
    intro z hz hz' y hy hys
    have hz0 := hk0.trans_le hz
    have ht : 1 < y/z := (one_lt_div hz0).mpr hy
    have hts : y/z ≤ s := (div_le_iff₀ hz0).mpr hys
    have h := e.local_fall hh (hk.trans hz) hz0 hz' ht (hts.trans_lt hsr) (hg _ ht hts)
    rwa [div_mul_cancel₀ _ hz0.ne'] at h
  have hpow : ∀ n : ℕ, ∀ y, k < y → y ≤ s^n*k → g y < y := by
    intro n
    induction n with
    | zero =>
      intro y hy hy'
      rw [pow_zero, one_mul] at hy'
      exact False.elim (hy.not_ge hy')
    | succ n ih =>
      intro y hy hy'
      by_cases hprev : y ≤ s^n*k
      · exact ih y hy hprev
      have hkn : k ≤ s^n*k := by
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hs.le (n:=n)) hk0.le
      have hf : g (s^n*k) ≤ s^n*k := by
        rcases hkn.eq_or_lt with he | hne
        · rw [← he]; exact hfall
        · exact (ih _ hne le_rfl).le
      rw [pow_succ', mul_assoc] at hy'
      exact hstep _ hkn hf y (lt_of_not_ge hprev) hy'
  intro y hy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y/k) hs
  exact hpow n y hy ((div_lt_iff₀ hk0).mp hn).le

end Equilibrium

/-! ## The hypotheses of the normalized tail theorem -/

/-- No restriction on the supplied policy below the floor is needed. -/
def v (P : Market) (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  if P.a ≤ k then P.V g k / k^P.d else 0

def w (P : Market) (g : ℝ → ℝ) (k : ℝ) : ℝ := P.W g k / k^P.d

def ratio (g : ℝ → ℝ) (k : ℝ) := g k / k

namespace Feasible

lemma V_zero (h : P.Feasible g) (hk : P.a ≤ 0) : P.V g 0 = 0 := by
  have hb := h.V_le hk
  rw [Real.zero_rpow P.d_pos.ne', mul_zero] at hb
  exact le_antisymm hb (h.V_nonneg hk)

/-- The relation still holds at zero, without division by a positive balance. -/
lemma scaled (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) :
    P.v g k * k^P.d = P.V g k := by
  rcases (P.floor_nonneg.trans hk).eq_or_lt with he | hp
  · subst k
    rw [Real.zero_rpow P.d_pos.ne', mul_zero, h.V_zero hk]
  · unfold v
    rw [if_pos hk, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp P.d).ne']

lemma upper (h : P.Feasible g) (k : ℝ) (hk : 0 ≤ k) :
    P.v g k ≤ P.ceiling := by
  unfold v
  split_ifs with ha
  · rcases hk.eq_or_lt with he | hp
    · subst k
      rw [h.V_zero ha, zero_div]
      exact P.ceiling_pos.le
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hp P.d)).mpr (h.V_le ha)
  · exact P.ceiling_pos.le

lemma normalized (h : P.Feasible g) {k t : ℝ} (hk : 0 < k)
    (ht : 0 ≤ t) (htr : t ≤ P.R) (ha : P.a ≤ t*k) :
    ((P.R*k-t*k)^P.d + P.η*P.V g (t*k)) / k^P.d =
      (P.R-t)^P.d + P.η*P.v g (t*k)*t^P.d := by
  apply (div_eq_iff (Real.rpow_pos_of_pos hk P.d).ne').mpr
  have he := h.scaled ha
  rw [Real.mul_rpow ht hk.le] at he
  rw [← sub_mul, Real.mul_rpow (sub_nonneg.mpr htr) hk.le, ← he]
  ring

lemma ratio_bounds (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) :
    0 ≤ ratio g k ∧ ratio g k ≤ P.R ∧ ratio g k*k = g k :=
  ⟨div_nonneg (P.floor_nonneg.trans (h _ hk).1) hp.le,
    (div_le_iff₀ hp).mpr (h _ hk).2, div_mul_cancel₀ _ hp.ne'⟩

lemma identities (h : P.Feasible g) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) :
    P.w g k = (P.R-ratio g k)^P.d + P.η*P.v g (ratio g k*k)*(ratio g k)^P.d ∧
    P.w g k = P.β * P.v g k + (1-P.β)*(P.R-ratio g k)^P.d := by
  obtain ⟨hr, hR, he⟩ := h.ratio_bounds hk hp
  constructor
  · have ha : P.a ≤ ratio g k*k := he.symm ▸ (h _ hk).1
    have hu := h.normalized hp hr hR ha
    rw [he] at hu ⊢
    exact hu
  · unfold w
    apply (div_eq_iff (Real.rpow_pos_of_pos hp P.d).ne').mpr
    have hflow : P.flow g k = (P.R-ratio g k)^P.d*k^P.d := by
      rw [← Real.mul_rpow (sub_nonneg.mpr hR) hp.le, sub_mul, he]
      rfl
    rw [h.accounting hk, hflow, ← h.scaled hk]
    ring

end Feasible

namespace Equilibrium

lemma lower (e : P.Equilibrium g) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) :
    P.B^P.d ≤ P.v g k := by
  have hi := e.ic hk hk (P.keep_feasible hk)
  rw [P.hold_eq, Real.mul_rpow P.B_pos.le hp.le] at hi
  have hcur := mul_nonneg P.η_pos.le (e.feasible.V_nonneg hk)
  have hcont := mul_le_mul_of_nonneg_right P.η_lt.le
    (e.feasible.V_nonneg (e.feasible _ hk).1)
  have hs := e.feasible.recursion hk
  unfold W at hi
  unfold v
  rw [if_pos hk]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp P.d)).mpr
  linarith only [hi, hcur, hcont, hs]

lemma deviation (e : P.Equilibrium g) (t : ℝ) (ht : 0 < t) (htr : t < P.R) :
    ∀ᶠ k in atTop, (P.R-t)^P.d + P.η*P.v g (t*k)*t^P.d ≤ P.w g k := by
  filter_upwards [eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (P.a/t)] with k hk hp htk
  have ha : P.a ≤ t*k := (div_le_iff₀' ht).mp htk
  have hi := e.ic hk ha (mul_le_mul_of_nonneg_right htr.le hp.le)
  rw [← e.feasible.normalized hp ht.le htr.le ha]
  exact div_le_div_of_nonneg_right hi (Real.rpow_pos_of_pos hp P.d).le

/-- This is the only use of the independently checked normalized theorem. -/
theorem no_falling_tail (e : P.Equilibrium g) (hh : P.High) :
    ¬ (∀ᶠ k in atTop, ratio g k ∈ Icc (0:ℝ) 1) := by
  refine StrictSaving.no_dissaving_tail P.R P.β P.δ P.γ (P.v g) (P.w g) (ratio g)
    P.return_gt P.beta_pos P.beta_lt P.delta_pos P.delta_lt P.gamma_pos P.gamma_lt
    P.finite (P.high_iff.mp hh) ⟨P.ceiling, P.ceiling_pos, e.feasible.upper⟩
    ⟨P.B^P.d, Real.rpow_pos_of_pos P.B_pos _, ?_⟩ ?_ e.deviation
  · filter_upwards [eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ)]
      with k hk hp using e.lower hk hp
  · filter_upwards [eventually_ge_atTop P.a, eventually_gt_atTop (0:ℝ)]
      with k hk hp using e.feasible.identities hk hp

/-- For every pure stationary equilibrium of the game, a strictly high
return forces strictly higher next wealth at every feasible positive state.
The feasibility and incentive conditions include both endpoints. -/
theorem strict_saving (e : P.Equilibrium g) (hh : P.High)
    {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) : k < g k := by
  by_contra! hf
  have above := e.fall_above hh hk hp hf
  apply e.no_falling_tail hh
  filter_upwards [eventually_gt_atTop k] with y hy
  have hy0 := hp.trans hy
  have hya := hk.trans hy.le
  exact ⟨(e.feasible.ratio_bounds hya hy0).1,
    (div_le_one hy0).mpr (above y hy).le⟩

end Equilibrium
end Market

/-- Standalone statement with the economic assumptions expanded. In
particular, values are actual discounted utilities, not free variables. -/
theorem global_strict_saving (R β δ γ a : ℝ) (g : ℝ → ℝ)
    (ha : 0 ≤ a) (hR : 1 < R)
    (hb : 0 < β) (hb' : β < 1) (hd : 0 < δ) (hd' : δ < 1)
    (hc : 0 < γ) (hc' : γ < 1) (hfinite : δ * R^(1-γ) < 1)
    (hhigh : 1 + (1-δ)/(β*δ) < R)
    (hfeas : ∀ k, a ≤ k → a ≤ g k ∧ g k ≤ R*k)
    (hopt :
      let u := fun c : ℝ => c^(1-γ)/(1-γ)
      let V := fun k : ℝ => ∑' n : ℕ, δ^n * u (R*g^[n] k - g (g^[n] k))
      ∀ k, a ≤ k → ∀ y, a ≤ y → y ≤ R*k →
        u (R*k-y) + β*δ*V y ≤ u (R*k-g k) + β*δ*V (g k)) :
    ∀ k, a ≤ k → 0 < k → k < g k := by
  let P : Market := ⟨R, β, δ, γ, a, ha, hR, hb, hb', hd, hd', hc, hc', hfinite⟩
  have e : P.Equilibrium g := ⟨hfeas,hopt⟩
  exact fun _ hk hp => e.strict_saving hhigh hk hp

#print axioms Market.actual_converges
#print axioms Market.Equilibrium.fall_above
#print axioms Market.Equilibrium.strict_saving
#print axioms global_strict_saving

end GlobalStrictSaving

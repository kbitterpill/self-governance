import Signs

/-!
The two-date comparison controls arbitrarily long plans in [1,x].
The first reward after the initial date receives weight η. Rewards
thereafter have successive ratio δ. Intermediate balances may move
in either direction. There is no assumption that the intervening selves
would carry out the prescribed plan.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Detours
variable {P : Market} {x : ℝ}

def target (P : Market) (x : ℝ) := x^P.d*P.growthValue x
def next (P : Market) (x v : ℝ) := (P.R*v-x)^P.d+P.δ*target P x
def direct (P : Market) (x : ℝ) := (P.R-x)^P.d+P.η*target P x

/-- The value of entering a list of intermediate balances from date one
onwards and then arriving at the target. -/
def later (P : Market) (x : ℝ) : ℝ → List ℝ → ℝ
  | v, [] => next P x v
  | v, y::ys => (P.R*v-y)^P.d+P.δ*later P x y ys

def today (P : Market) (x : ℝ) : List ℝ → ℝ
  | [] => direct P x
  | y::ys => (P.R-y)^P.d+P.η*later P x y ys

def wait (P : Market) (path : ℕ → ℝ) :=
  (P.R-path 0)^P.d+P.η*(∑' n : ℕ, P.δ^n * (P.R*path n-path (n+1))^P.d)

lemma initial (h : P.passesDelayTest x) {y : ℝ} (hy : y ∈ Icc 1 x) :
    (P.R-y)^P.d+P.η*next P x y ≤ direct P x := by
  unfold next direct target
  simpa only [mul_assoc] using h.2.2 y hy

/-- The cost of reaching the higher target now falls with wealth. -/
private lemma cost (P : Market) {t y : ℝ} (ht : 1 ≤ t) (hy : y ≤ x) (hx : x < P.R) :
    (P.R*t-y)^P.d - (P.R*t-x)^P.d ≤ (P.R-y)^P.d-(P.R-x)^P.d := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [mul_one]
  rcases hy.eq_or_lt with rfl|hy
  · simp
  let F := fun a : ℝ => -((P.R-a)^P.d)/P.η
  have id (a : ℝ) : P.η*F a = -((P.R-a)^P.d) := mul_div_cancel₀ _ P.η_pos.ne'
  have h1 := P.strict_switch F hy (by simpa using hx.le) ht (by rw [mul_one,id,id];ring)
  rw [id,id] at h1
  linarith only [h1]

lemma after_first (h : P.passesDelayTest x) {t y : ℝ} (ht : 1 ≤ t) (hy : y ∈ Icc 1 x) :
    (P.R*t-y)^P.d + P.δ*next P x y ≤ next P x t := by
  have h1 := initial h hy
  unfold direct at h1
  have h2 := Real.rpow_le_rpow (sub_nonneg.mpr h.2.1.le)
    (sub_le_sub_left hy.2 P.R) P.d_pos.le
  have gap : next P x y ≤ target P x := by
    apply le_of_mul_le_mul_left _ P.η_pos
    linarith only [h1,h2]
  change _ ≤ (P.R*t-x)^P.d+P.δ*target P x
  linarith only [h1,cost P ht hy.2 h.2.1,mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr P.η_lt.le)]

lemma finite (h : P.passesDelayTest x) (ys : List ℝ) (inside : ∀ y ∈ ys, y ∈ Icc 1 x) :
    today P x ys ≤ direct P x := by
  have go (vs : List ℝ) (hvs : ∀ v ∈ vs, v ∈ Icc 1 x) (t : ℝ) (ht : 1 ≤ t) :
      later P x t vs ≤ next P x t := by
    induction vs generalizing t with
    | nil => exact le_rfl
    | cons v vs ih =>
      obtain ⟨hv,hs⟩ := List.forall_mem_cons.mp hvs
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (ih hs _ hv.1) P.delta_pos.le)
        _).trans (after_first h ht hv)
  cases ys with
  | nil => exact le_rfl
  | cons y ys =>
    obtain ⟨hy,hs⟩ := List.forall_mem_cons.mp inside
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (go ys hs _ hy.1) P.η_pos.le)
      _).trans (initial h hy)

lemma infinite (h : P.passesDelayTest x) (p : ℕ → ℝ) (inside : ∀ n, p n ∈ Icc 1 x) :
    wait P p ≤ direct P x := by
  have hx := zero_lt_one.trans h.1
  have ht : 0 ≤ target P x := mul_nonneg (Real.rpow_nonneg hx.le P.d)
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.2.1.le) _) (SavingTest.denominator
      (P:=P) ⟨h.1.le,h.2.1.le⟩).le)
  have hcost (n : ℕ) : x ≤ P.R*p n :=
    h.2.1.le.trans (le_mul_of_one_le_right P.return_pos.le (inside n).1)
  let a := fun n : ℕ => P.δ^n * (P.R*p n-p (n+1))^P.d
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (pow_nonneg P.delta_pos.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr ((inside (n+1)).2.trans (hcost n))) P.d)
  have part (n : ℕ) :
      ∑ j ∈ Finset.range n, a j + P.δ^n*next P x (p n) ≤ next P x (p 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := mul_le_mul_of_nonneg_left (after_first h (inside n).1 (inside (n+1)))
        (pow_nonneg P.delta_pos.le n)
      rw [Finset.sum_range_succ,pow_succ]
      change (∑ j ∈ Finset.range n, a j)+P.δ^n*(P.R*p n-p (n+1))^P.d+
        P.δ^n * P.δ * next P x (p (n+1)) ≤ next P x (p 0)
      linarith only [ih,hstep]
  have term : Summable a := by
    have upper (n : ℕ) : a n ≤ P.δ^n*(P.R*x)^P.d := by
      have hb := (inside (n+1)).2.trans (hcost n)
      have hz := zero_le_one.trans (inside (n+1)).1
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hb)
        ((sub_le_self _ hz).trans (mul_le_mul_of_nonneg_left (inside n).2 P.return_pos.le))
        P.d_pos.le) (pow_nonneg P.delta_pos.le n)
    exact Summable.of_nonneg_of_le ha upper
      (((hasSum_geometric_of_lt_one P.delta_pos.le P.delta_lt).mul_right _).summable)
  have bound : ∑' n, a n ≤ next P x (p 0) := by
    apply le_of_tendsto term.hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun n => ?_
    have hv : 0 ≤ next P x (p n) := add_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr (hcost n)) _) (mul_nonneg P.delta_pos.le ht)
    exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg P.delta_pos.le n) hv)).trans (part n)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left bound P.η_pos.le)
    _).trans (initial h (inside 0))

/-- A single factor defeats all lists and all infinite detours if and
only if there is a saving equilibrium at some positive balance. -/
theorem all_detours (P : Market) :
    P.someSaving ↔ ∃ x : ℝ, 1 < x ∧ x < P.R ∧
      (∀ ys : List ℝ, (∀ y ∈ ys, y ∈ Icc 1 x) → today P x ys ≤ direct P x) ∧
      (∀ p : ℕ → ℝ, (∀ n, p n ∈ Icc 1 x) → wait P p ≤ direct P x) := by
  rw [(delays_exact P).1]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,h.1,h.2.1,finite h,infinite h⟩
  rintro ⟨x,hx,hR,all,_⟩
  refine ⟨x,hx,hR,fun y hy => ?_⟩
  have h := all [y] (by simpa using hy)
  simpa only [today,later,next,direct,target,mul_assoc] using h

#print axioms all_detours
end Detours
end GlobalStrictSaving.Market

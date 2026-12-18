import ClockCoverage
import FiniteGuarantee

/-!
# Extracting a finite schedule from the optimal Bellman recursion

The first positive-height layer extending above the reservation value
determines the cutoff. An empty set of such layers gives cutoff zero.
No restrictions are made on zero heights, atoms or tied probabilities.
-/

noncomputable section
open Finset Selection.Midpoint

namespace Selection.Clock

variable {N k : ℕ}

def predecessor (a : ℕ → ℝ) (j : ℕ) :=
  (if j = 0 then 1 else a (j-1)) - a j

def history (q : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i+1 => fun j => history q i j + q i j * predecessor (history q i) j

theorem history_step (q : ℕ → ℕ → ℝ) (i j : ℕ) :
    history q (i+1) j = history q i j + q i j * occupancy (history q) i j := by
  rw [history]
  rfl

theorem history_nn (q : ℕ → ℕ → ℝ) (hq : ∀ i j, q i j ∈ Set.Icc (0:ℝ) 1)
    (i j : ℕ) : 0 ≤ occupancy (history q) i j := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [occupancy, history]
  | succ i ih =>
    have hremaining := mul_nonneg (sub_nonneg.mpr (hq i j).2) (ih j)
    cases j with
    | zero =>
      simp only [occupancy, if_true]
      rw [history_step]
      simp only [occupancy, if_true] at hremaining ⊢
      linarith only [hremaining]
    | succ j =>
      have hin := mul_nonneg (hq i j).1 (ih j)
      simp only [occupancy, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [history_step, history_step]
      simp only [occupancy, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hremaining hin ⊢
      linarith only [hremaining,hin]

def fromCutoffs (hN : 0 < N) (k : ℕ) (q : ℕ → ℕ → ℝ)
    (hq : ∀ i j, q i j ∈ Set.Icc (0:ℝ) 1) : Schedule N k where
  positive := hN
  A := history q
  X := fun i j => q i j * occupancy (history q) i j
  start := by intros; simp [history]
  step := fun i _ j _ => history_step _ i j
  nonneg := fun i _ j _ => mul_nonneg (hq i j).1 (history_nn q hq i j)
  legal := fun i _ j _ => mul_le_of_le_one_left (history_nn q hq i j) (hq i j).2

private theorem prob_anti (D : Layers) {a b : ℕ} (hab : a ≤ b) (hb : b < D.size) :
    D.prob b ≤ D.prob a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (D.nested b hb).trans (ih (by omega))

private theorem base_mono (D : Layers) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.size) :
    D.base a ≤ D.base b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [D.base_succ]
    exact le_add_of_le_of_nonneg (ih (by omega)) (D.nonneg b hb)

theorem cutoff_exists (D : Layers) (d : ℝ) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, ∀ r < D.size,
      (0 < D.below r d → q ≤ D.prob r) ∧
      (D.below r d < D.height r → D.prob r ≤ q) := by
  classical
  by_cases h : ∃ l, l < D.size ∧ D.below l d < D.height l
  · let l := Nat.find h
    have hl : l < D.size ∧ D.below l d < D.height l := Nat.find_spec h
    refine ⟨D.prob l, D.rank l hl.1, ?_⟩
    intro r hr
    constructor
    · intro hpos
      apply prob_anti D _ hl.1
      by_contra! hrl
      have hlow : d < D.base (l+1) := by
        by_contra! hge
        have hle := (base_mono D (Nat.le_succ l) hl.1).trans hge
        have e := hl.2
        rw [Layers.below, min_eq_left hge, min_eq_left hle, D.base_succ] at e
        linarith only [e]
      have hd := hlow.le.trans (base_mono D hrl hr.le)
      rw [Layers.below, min_eq_right hd] at hpos
      exact (not_lt_of_ge (min_le_right (D.base (r+1)) d)) (sub_pos.mp hpos)
    · intro habove
      exact prob_anti D (Nat.find_min' h ⟨hr,habove⟩) hr
  · refine ⟨0, ⟨le_rfl,zero_le_one⟩, ?_⟩
    intro r hr
    exact ⟨fun _ => (D.rank r hr).1, fun e => False.elim (h ⟨r,hr,e⟩)⟩

private theorem split_exact {w h l p q : ℝ} (hw : 0 ≤ w) (hl : l ∈ Set.Icc (0:ℝ) h)
    (hleft : 0 < l → q ≤ p) (hright : l < h → p ≤ q) :
    h * min (q*w) (p*w) = l*(q*w)+(h-l)*(p*w) := by
  rcases lt_trichotomy q p with hqp|hqp|hqp
  · have eq : h = l := le_antisymm (le_of_not_gt fun e => hqp.not_ge (hright e)) hl.2
    rw [min_eq_left (mul_le_mul_of_nonneg_right hqp.le hw), eq]
    ring
  · rw [hqp, min_self]
    ring
  · have eq : l = 0 := le_antisymm (le_of_not_gt fun e => hqp.not_ge (hleft e)) hl.1
    rw [min_eq_right (mul_le_mul_of_nonneg_right hqp.le hw), eq]
    ring

/-- One finite schedule attains the optimum in the aggregate for the
chosen law. This is not a simultaneous optimality claim over all laws. -/
theorem bellman_schedule (D : Layers) (hN : 0 < N) (k : ℕ) :
    ∃ G : Schedule N k, D.layerSum G.finite = D.value N k := by
  let q := fun i j => Classical.choose (cutoff_exists D (D.decision N k i j))
  have hq (i j : ℕ) : q i j ∈ Set.Icc (0:ℝ) 1 :=
    (Classical.choose_spec (cutoff_exists D (D.decision N k i j))).1
  let G := fromCutoffs hN k q hq
  refine ⟨G, ?_⟩
  have ha : ∀ j < k, history q 0 j = 0 := G.start
  rw [← D.total_account (n := N) ha]
  unfold Layers.layerSum Schedule.finite
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← D.by_layers]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  have cut := (Classical.choose_spec (cutoff_exists D (D.decision N k i j))).2 r hr'
  have hf : flow (history q) i j = q i j * occupancy (history q) i j := by
    rw [flow, history_step, add_sub_cancel_left]
  rw [hf]
  exact split_exact (history_nn q hq i j) (D.below_mem hr' _) cut.1 cut.2

end Selection.Clock

import StaggerPaths

/-!
# Staggered cells

`edge L j i` starts the cell in auxiliary column j at grid date i.
Paths use column zero for a constant one; thus paper column j is
column j + 1 here. Adjacent auxiliary columns are staggered by half
a cell. The formal real-valued array has the required initial row.
-/

noncomputable section
open MeasureTheory Set

namespace Selection.Midpoint

def scale (n k : ℕ) : ℝ := (n:ℝ) - (k:ℝ)/2

def half (L : ℝ) : ℝ := 1/(2*L)

def edge (L : ℝ) (j i : ℕ) : ℝ := ((i:ℝ) - (j:ℝ)/2)/L

def residue (k j : ℕ) : ℝ := ((k:ℝ) - (j:ℝ))/2

theorem scale_pos {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) : 0 < scale n k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  unfold scale
  linarith

theorem half_nonneg {L : ℝ} (hL : 0 < L) : 0 ≤ half L := by
  unfold half
  positivity

theorem half_size {L : ℝ} (hL : 0 < L) : 2 * half L * L = 1 := by
  unfold half
  field_simp

theorem edge_width {L : ℝ} (hL : 0 < L) (j i : ℕ) :
    L * (edge L j (i+1) - edge L j i) = 1 := by
  unfold edge
  push_cast
  field_simp
  ring

theorem edge_left {L : ℝ} (hL : 0 < L) (j i : ℕ) :
    edge L (j+1) i = edge L j i - half L := by
  unfold edge half
  push_cast
  field_simp
  ring

theorem edge_right {L : ℝ} (hL : 0 < L) (j i : ℕ) :
    edge L (j+1) (i+1) = edge L j i + half L := by
  unfold edge half
  push_cast
  field_simp
  ring

theorem edge_mono {L : ℝ} (hL : 0 < L) (j i : ℕ) :
    edge L j i ≤ edge L j (i+1) := by
  unfold edge
  apply div_le_div_of_nonneg_right _ hL.le
  push_cast
  linarith

theorem switch_right {k n j l : ℕ} (hk : 0 < k) (hn : k ≤ n) (hj : j < k)
    (hl : l ≤ n-k+j) :
    edge (scale n k) j l + half (scale n k) ≤ 1 := by
  have hL := scale_pos hk hn
  rw [← edge_right hL]
  unfold edge
  apply (div_le_iff₀ hL).mpr
  have ha : l + k ≤ n + j := by omega
  have hb : (l:ℝ) + k ≤ (n:ℝ) + j := by exact_mod_cast ha
  have hc : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
  unfold scale
  push_cast
  linarith

theorem edge_last {k n j : ℕ} (hk : 0 < k) (hn : k ≤ n) (hj : j ≤ k) :
    1 ≤ edge (scale n k) j n := by
  unfold edge
  apply (le_div_iff₀ (scale_pos hk hn)).mpr
  have hc : (j:ℝ) ≤ k := by exact_mod_cast hj
  unfold scale
  linarith

theorem edge_residue {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (j : ℕ) :
    scale n k * (edge (scale n k) j n - 1) = residue k j := by
  unfold edge
  rw [mul_sub, mul_div_cancel₀ _ (scale_pos hk hn).ne']
  unfold scale residue
  ring

namespace Paths

variable {k : ℕ} (P : Paths k)

/-- The unadjusted cell average, with real array entries. -/
def raw (L : ℝ) (i j : ℕ) :=
  L * ∫ s in edge L j i..edge L j (i+1), P.U j s

/-- Initial row correction. Only auxiliary column one can change. -/
def initial (L : ℝ) (j : ℕ) := if j = 0 then 0 else P.raw L 0 j

def array (L : ℝ) (i j : ℕ) :=
  P.raw L i j - if i = 0 then P.initial L j else 0

@[simp] theorem array_zero (L : ℝ) (j : ℕ) : P.array L 0 (j+1) = 0 := by
  simp [array, initial]

@[simp] theorem array_source {L : ℝ} (hL : 0 < L) (i : ℕ) :
    P.array L i 0 = 1 := by
  simp only [array, initial, if_true, ite_self, sub_zero, raw, P.source,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact edge_width hL 0 i

theorem initial_nonneg {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : j ≤ k) :
    0 ≤ P.initial L j := by
  cases j with
  | zero => simp [initial]
  | succ j =>
    rw [initial, if_neg (Nat.succ_ne_zero j), raw]
    apply mul_nonneg hL.le
    apply intervalIntegral.integral_nonneg (edge_mono hL _ _)
    intro x _
    rcases le_total x 0 with h | h
    · exact (P.before j hj x h).ge
    · exact (P.before j hj 0 le_rfl).symm.le.trans (P.mono _ hj h)

private theorem flat_before {j : ℕ} (hj : j < k) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 0) : (∫ x in a..b, P.U (j+1) x) = 0 := by
  calc
    _ = ∫ _ in a..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      exact P.before j hj x (hx.2.trans hb)
    _ = 0 := intervalIntegral.integral_zero

theorem raw_at_start {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : j < k)
    (hjpos : 0 < j) : P.raw L 0 (j+1) = 0 := by
  have hc : (1:ℝ) ≤ j := by exact_mod_cast hjpos
  have he : edge L (j+1) (0+1) ≤ 0 := by
    unfold edge
    apply div_nonpos_of_nonpos_of_nonneg _ hL.le
    push_cast
    linarith
  unfold raw
  rw [P.flat_before hj (edge_mono hL _ _) he, mul_zero]

theorem array_eq_raw {L : ℝ} (hL : 0 < L) {j l : ℕ}
    (hj : j < k) (h : l ≠ 0 ∨ j ≠ 0) :
    P.array L l (j+1) = P.raw L l (j+1) := by
  by_cases hl : l = 0
  · subst l
    rw [P.array_zero, P.raw_at_start hL hj (Nat.pos_of_ne_zero (h.resolve_left (not_not.mpr rfl)))]
  · simp [array, hl]

/-- At the very first switch the direct time-zero inequality covers
the entire removed intercept. -/
theorem first_switch {L p : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p/2) * P.part 0 (p*L/(1-p/2)) ≤
      P.array L 0 1 + p*L*(tail (P.U 0) (edge L 0 0) - tail (P.U 1) (edge L 1 0)) := by
  have ht : edge L 1 0 ≤ 0 := by
    rw [show (1:ℕ) = 0+1 by rfl, edge_left hL]
    simp only [edge, Nat.cast_zero, zero_div, sub_zero, zero_sub]
    exact neg_nonpos.mpr (half_nonneg hL)
  have heq : tail (P.U 1) (edge L 1 0) = tail (P.U 1) 0 := by
    rw [← sub_eq_zero, tail_sub (P.cont 1 hk)]
    exact P.flat_before hk ht le_rfl
  have h0 := P.scaled_cut hk hL hp hp1 0 zero_le_one
  rw [P.before 0 hk 0 le_rfl, mul_zero] at h0
  rw [heq, show edge L 0 0 = 0 by simp [edge], P.array_zero]
  exact h0

/-- Per-column comparison, before adding the terminal inventory terms. -/
theorem intercept {n l j : ℕ} (hk : 0 < k) (hn : k ≤ n) (hj : j < k)
    (hl : l ≤ n-k+j) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p/2) * P.part j (p*(scale n k)/(1-p/2)) ≤
      P.array (scale n k) l (j+1) +
      p*(scale n k)*(tail (P.U j) (edge (scale n k) j l) -
        tail (P.U (j+1)) (edge (scale n k) (j+1) l)) := by
  have hL := scale_pos hk hn
  by_cases h : l = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact P.first_switch hk hL hp hp1
  have hnz : l ≠ 0 ∨ j ≠ 0 := not_and_or.mp h
  rw [P.array_eq_raw hL hj hnz, raw, edge_left hL, edge_right hL]
  exact cell_comparison (P.cont _ hj) (P.mono _ hj)
    (P.cont _ hj.le) (P.mono _ hj.le)
    hL (half_nonneg hL) (half_size hL) hp (switch_right hk hn hj hl)
    (P.scaled_cut hj hL hp hp1)

end Paths
end Selection.Midpoint

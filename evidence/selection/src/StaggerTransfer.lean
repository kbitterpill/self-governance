import StaggerGrid

/-!
# The switch estimate on the whole array

The shifted convention uses predecessor column zero. For usual
zero-based indexing see `midpoint_transfer` below.
-/

noncomputable section
open MeasureTheory Set

namespace Selection.Midpoint

/-- Constraints are imposed only at columns that appear in the test. -/
structure Switches (n k : ℕ) (l : ℕ → ℕ) : Prop where
  ordered : ∀ j, j+1 < k → l j ≤ l (j+1)
  deadline : ∀ j < k, l j ≤ n-k+j

def switchValue (n k : ℕ) (A : ℕ → ℕ → ℝ) (p : ℝ) (l : ℕ → ℕ) :=
  ∑ j ∈ Finset.range k, (A (l j) (j+1) +
    p * ∑ i ∈ Finset.Ico (l j) n, (A i j - A i (j+1)))

namespace Paths

variable {k n : ℕ} (P : Paths k)

/-- Amount removed from a suffix when calibrating the initial row. -/
def charge (L : ℝ) (l j : ℕ) : ℝ := if l = 0 then P.initial L j else 0

def potential (L : ℝ) (l : ℕ → ℕ) (j : ℕ) :=
  residue k j * P.U j 1 - if j < k then P.charge L (l j) j else 0

theorem potential_zero (L : ℝ) (l : ℕ → ℕ) :
    P.potential L l 0 = (k:ℝ)/2 := by
  simp [potential, residue, charge, initial, P.source]

theorem potential_end (L : ℝ) (l : ℕ → ℕ) :
    P.potential L l k = 0 := by
  simp [potential, residue]

private theorem terminal_integral (hk : 0 < k) (hn : k ≤ n) {j : ℕ} (hj : j ≤ k) :
    scale n k * (∫ s in (1:ℝ)..edge (scale n k) j n, P.U j s) =
      residue k j * P.U j 1 := by
  have heq : (∫ s in (1:ℝ)..edge (scale n k) j n, P.U j s) =
              ∫ _ in (1:ℝ)..edge (scale n k) j n, P.U j 1 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (edge_last hk hn hj)]
    intro t ht
    exact P.after j hj t ht.1
  rw [heq, intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, edge_residue hk hn]

/-- The cells abut. The extension beyond time one accounts for the
exact terminal weight, including the last half-cell. -/
theorem raw_suffix (hk : 0 < k) (hn : k ≤ n) {j l : ℕ}
    (hj : j ≤ k) (hl : l ≤ n) :
    (∑ i ∈ Finset.Ico l n, P.raw (scale n k) i j) =
       scale n k * tail (P.U j) (edge (scale n k) j l) + residue k j * P.U j 1 := by
  unfold raw tail
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico
        (a := edge (scale n k) j) hl (fun _ _ => (P.cont _ hj).intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
         ((P.cont _ hj).intervalIntegrable (edge (scale n k) j l) 1)
         ((P.cont _ hj).intervalIntegrable 1 (edge (scale n k) j n)),
       mul_add, P.terminal_integral hk hn hj]

theorem suffix (hk : 0 < k) (hn : k ≤ n) {j l : ℕ}
    (hj : j ≤ k) (hl : l ≤ n) :
    (∑ i ∈ Finset.Ico l n, P.array (scale n k) i j) =
       scale n k * tail (P.U j) (edge (scale n k) j l) +
       residue k j * P.U j 1 - P.charge (scale n k) l j := by
  have hpos := hk.trans_le hn
  have hz : (0 ∈ Finset.Ico l n) ↔ l = 0 := by simp [hpos]
  unfold array
  rw [Finset.sum_sub_distrib, P.raw_suffix hk hn hj hl,
      Finset.sum_ite_eq' (Finset.Ico l n) 0 (fun _ => P.initial (scale n k) j)]
  simp only [hz, charge]

theorem one_column {p : ℝ} {l : ℕ → ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (sw : Switches n k l) {j : ℕ} (hj : j < k) :
    (1-p/2) * P.part j (p*(scale n k)/(1-p/2)) +
      p*(P.potential (scale n k) l j - P.potential (scale n k) l (j+1)) ≤
    P.array (scale n k) (l j) (j+1) +
      p * ∑ i ∈ Finset.Ico (l j) n,
        (P.array (scale n k) i j - P.array (scale n k) i (j+1)) := by
  have hl := sw.deadline j hj
  have hln : l j ≤ n := by omega
  have prev : (if j+1 < k then P.charge (scale n k) (l (j+1)) (j+1) else 0) ≤
              P.charge (scale n k) (l j) (j+1) := by
    have hnneg := P.initial_nonneg (scale_pos hk hn) (j := j+1) hj
    unfold charge
    split_ifs with hs ha hb
    all_goals first | exact le_refl _ | exact hnneg | (have horder := sw.ordered j hs; omega)
  have hb := P.intercept hk hn hj hl hp hp1
  have hc := mul_le_mul_of_nonneg_left prev hp
  rw [Finset.sum_sub_distrib, P.suffix hk hn hj.le hln, P.suffix hk hn hj hln]
  unfold potential
  rw [if_pos hj]
  linarith only [hb, hc]

/-- Half-step transfer. The same real array works for every rank
fraction and every allowed switch vector, without requiring a
flow interpretation of that array. -/
theorem midpoint (hk : 0 < k) (hn : k ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) {l : ℕ → ℕ} (sw : Switches n k l) :
    p*(k:ℝ)/2 + (1-p/2)*P.coverage (p*scale n k/(1-p/2)) ≤
    switchValue n k (P.array (scale n k)) p l := by
  have h := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj => P.one_column hk hn hp hp1 sw (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (P.potential (scale n k) l),
      P.potential_zero, P.potential_end] at h
  unfold switchValue coverage
  linarith only [h]

end Paths
end Selection.Midpoint

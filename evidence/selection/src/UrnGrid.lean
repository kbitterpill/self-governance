import UrnProcess
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rescaled centered cells for averaging over time

Centers are 2s/(2n−1). The last cell ends at one. The first center
has zero weight in the moment functions, so its half-cell suffices.
-/

open Set Finset
noncomputable section
namespace SelectionUrn.Grid

/-- A primitive with a nonnegative derivative admitting lower tangents. -/
structure LowerTangents (F f : ℝ → ℝ) : Prop where
  deriv : ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt F (f z) z
  nonneg : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ f z
  zero : f 0 = 0
  lower : ∀ x ∈ Icc (0:ℝ) 1, ∃ d : ℝ, 0 ≤ d ∧
    ∀ z ∈ Icc (0:ℝ) 1, f x + d * (z-x) ≤ f z

private theorem LowerTangents.cell {F f : ℝ → ℝ} (h : LowerTangents F f)
    {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hx : x ∈ Icc (0:ℝ) 1) (hm : 2*x ≤ a+b) :
    (b-a)*f x ≤ F b - F a := by
  obtain ⟨d,hd,hline⟩ := h.lower x hx
  let G := fun z => F z - f x * z - d/2 * (z-x)^2
  let g := fun z => f z - f x - d/2 * (2 * (z-x))
  have hdG (z : ℝ) (hz : z ∈ Icc a b) : HasDerivAt G (g z) z := by
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨ha.trans hz.1, hz.2.trans hb⟩
    have hq := ((h.deriv z hz').fun_sub ((hasDerivAt_id' z).const_mul (f x))).fun_sub
      ((((hasDerivAt_id' z).sub_const x).fun_pow 2).const_mul (d/2))
    simpa only [G, g, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hq
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope G g hab
    (fun z hz => (hdG z hz).continuousAt.continuousWithinAt)
    (fun z hz => hdG z (Ioo_subset_Icc_self hz))
  have hgz : 0 ≤ g z := by
    have hl := hline z ⟨ha.trans hz.1.le, hz.2.le.trans hb⟩
    dsimp only [g]
    linarith only [hl]
  rw [hz', le_div_iff₀ (sub_pos.mpr hab)] at hgz
  have hpos := mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hm))
  dsimp only [G] at hgz
  linarith only [hgz, hpos]

def node (n s : ℕ) : ℝ := 2*s/(2*n-1:ℝ)
private def edge (n s : ℕ) : ℝ := if s = 0 then 0 else (2*s-1:ℝ)/(2*n-1:ℝ)

theorem den_pos {n : ℕ} (hn : 0 < n) : (0:ℝ) < 2*n-(1:ℝ) :=
  sub_pos.mpr (by exact_mod_cast (show 1 < 2*n by omega))

theorem node_mem {n s : ℕ} (hs : s < n) : node n s ∈ Icc (0:ℝ) 1 := by
  have hd := den_pos (by omega : 0 < n)
  unfold node
  refine ⟨by positivity, (div_le_one hd).mpr ?_⟩
  have ht : (s:ℝ)+1 ≤ n := by exact_mod_cast (show s+1 ≤ n by omega)
  linarith

private theorem LowerTangents.node_bound {F f : ℝ → ℝ} (h : LowerTangents F f)
    {n s : ℕ} (hs : s < n) :
    f (node n s)/n ≤ F (edge n (s+1)) - F (edge n s) := by
  have hn : 0 < n := by omega
  have hd := den_pos hn
  have ht : (s:ℝ)+1 ≤ n := by exact_mod_cast (show s+1 ≤ n by omega)
  have hright : edge n (s+1) = (2*s+1:ℝ)/(2*n-1:ℝ) := by
    simp only [edge, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    ring
  rw [hright]
  have hb : (2*s+1:ℝ)/(2*n-1:ℝ) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hx := node_mem hs
  by_cases hz : s = 0
  · subst s
    simp only [edge, if_true, node, Nat.cast_zero, mul_zero, zero_div, h.zero, zero_add]
    have hp : (0:ℝ) < 1/(2*n-1:ℝ) := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_add] at hb
    simpa only [h.zero, mul_zero] using h.cell le_rfl hb hp
      (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) (by linarith)
  · rw [edge, if_neg hz]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have ha : 0 ≤ (2*s-1:ℝ)/(2*n-1:ℝ) := div_nonneg (by linarith) hd.le
    have hab : (2*s-1:ℝ)/(2*n-1:ℝ) < (2*s+1:ℝ)/(2*n-1:ℝ) :=
      (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
    refine le_trans ?_ (h.cell ha hb hab hx (by unfold node; apply le_of_eq; ring))
    rw [div_eq_mul_one_div, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (h.nonneg _ hx)
    rw [← sub_div, div_le_div_iff₀ (by positivity) hd]
    linarith

theorem LowerTangents.average {F f : ℝ → ℝ} (h : LowerTangents F f)
    {n : ℕ} (hn : 0 < n) :
    (∑ s ∈ range n, f (node n s)) / n ≤ F 1 - F 0 := by
  have he : edge n n = 1 := by
    rw [edge, if_neg hn.ne', div_self (den_pos hn).ne']
  rw [sum_div]
  refine (sum_le_sum (fun s hs => h.node_bound (mem_range.mp hs))).trans ?_
  rw [sum_range_sub (fun s => F (edge n s)), he]
  simp [edge]

end SelectionUrn.Grid

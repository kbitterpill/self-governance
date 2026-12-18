import CountTransfer
import ClockTransfer

/-!
# The count comparison in the companion clock and midpoint notation

The identifications of the probability, expectation and change of
variables are definitional. The last corollary discharges the scalar
hypothesis of Selection.Clock.limsup_compare in the low-fraction range.
-/
open Real Set Filter
noncomputable section
namespace SelectionCounts

theorem clock_count_margin {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {β : ℝ} (hβ : 0 ≤ β) (hstop : 0.153+0.060/√k < √k*(1-β)) :
    ∀ p ∈ Icc (0:ℝ) 1, β * Selection.Midpoint.binCount n k p + 0.004*√k*p ≤
      p*(k:ℝ)/2 + (1-p/2)*β*Selection.Clock.count k (Selection.Midpoint.adjusted n k p) :=
  count_margin hk h hβ hstop

theorem clock_count_ratio {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {β : ℝ} (hβ : 0 ≤ β) (hstop : 0.153+0.060/√k < √k*(1-β)) :
    ∀ p ∈ Icc (0:ℝ) 1,
      (β+0.004*√k/n) * Selection.Midpoint.binCount n k p ≤
      p*(k:ℝ)/2 + (1-p/2)*β*Selection.Clock.count k (Selection.Midpoint.adjusted n k p) := by
  intro p hp
  have hn : 0 < n := by omega
  have hb := mul_le_mul_of_nonneg_left (Selection.Midpoint.bin_le_mean n k hp)
    (by positivity : 0 ≤ 0.004*√k/n)
  rw [show 0.004*√k/n*((n:ℝ)*p)=0.004*√k*p by field_simp] at hb
  rw [add_mul]
  exact (add_le_add le_rfl hb).trans (clock_count_margin hk h hβ hstop p hp)

open Selection.Clock

theorem clock_low_valid {n k : ℕ} (hk : 0 < k) (h : 50*k ≤ 39*n)
    {γ : ℕ → ℝ} (hvalid : ∀ N, k ≤ N → Valid N k (γ N))
    (hbox : ∀ N, k ≤ N → γ N ∈ Icc (0:ℝ) 1)
    (hstop : 0.153+0.060/√k < √k*(1-limsup γ atTop)) :
    Valid n k (limsup γ atTop + 0.004*√k/n) := by
  have hlo : ∀ᶠ N in atTop, 0 ≤ γ N := (eventually_ge_atTop k).mono fun N hN => (hbox N hN).1
  have hhi : ∀ᶠ N in atTop, γ N ≤ 1 := (eventually_ge_atTop k).mono fun N hN => (hbox N hN).2
  have hβ := le_limsup_of_frequently_le hlo.frequently (isBoundedUnder_of_eventually_le hhi)
  exact Selection.Clock.limsup_compare hk (by omega) hvalid hbox (clock_count_ratio hk h hβ hstop)

#print axioms SelectionCounts.clock_count_margin
#print axioms SelectionCounts.clock_count_ratio
#print axioms SelectionCounts.clock_low_valid

end SelectionCounts

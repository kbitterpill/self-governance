import Integrable

/-!
# The infimum over all positive horizons equals the limit

The definition of guarantee below uses all Borel probability laws
on the real line with nonnegative offers and finite positive mean.
Its benchmark is the product-measure integral of the best subset.
-/
noncomputable section
open Filter Topology Finset MeasureTheory Selection.General
namespace Selection.Horizons

variable {n k : ℕ}

private theorem available (h : n ≤ k) : options n k = options n n := by
  ext s
  have le := (card_le_univ s).trans_eq (Fintype.card_fin n)
  exact options_mem.trans ((iff_of_true (le.trans h) le).trans options_mem.symm)

private theorem excess_best (h : n ≤ k) (s : Fin n → ℝ) : best k s = best n s := by
  unfold best
  congr 1
  exact available h

private theorem excess_prophet (h : n ≤ k) (ν : Measure ℝ) :
    prophet ν id n k = prophet ν id n n := by
  unfold prophet
  exact integral_congr_ae (Eventually.of_forall fun s => excess_best h s)

private theorem excess_online (h : n ≤ k) (ν : Measure ℝ) :
    online ν id n k = online ν id n n := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [online]
      rw [ih (by omega : n ≤ k+1), ih (by omega : n ≤ k), ih (by omega : n ≤ n+1)]

theorem same_guarantee (hk : 0 < k) (hn : 0 < n) :
    guarantee k n = gamma k n := by
  rcases le_total k n with h|h
  · exact guarantee_eq hk h
  have eq : borelRatios k n = borelRatios n n := by
    unfold borelRatios
    simp_rw [excess_online h,excess_prophet h]
  rw [spare hn h,guarantee,eq]
  exact (guarantee_eq hn le_rfl).trans (spare hn le_rfl)

/-- A single statement with no limiting object or constant as input. -/
theorem all_horizons (hk : 0 < k) :
    Tendsto (guarantee k) atTop (𝓝 (sInf (guarantee k '' Set.Ioi 0))) ∧
    sInf (guarantee k '' Set.Ici k) = sInf (guarantee k '' Set.Ioi 0) ∧
    (∀ n, 0 < n → sInf (guarantee k '' Set.Ioi 0) < guarantee k n) ∧
    (∀ n, k ≤ n → sInf (guarantee k '' Set.Ioi 0) + 0.004*√k/n ≤ guarantee k n) := by
  obtain ⟨bound,strict,conv,hinf,infimum⟩ := every_capacity hk
  have eq : guarantee k '' Set.Ioi 0 = gamma k '' Set.Ioi 0 :=
    Set.EqOn.image_eq (fun n hn => same_guarantee hk hn)
  have eq' : guarantee k '' Set.Ici k = gamma k '' Set.Ici k :=
    Set.EqOn.image_eq (fun n hn => same_guarantee hk (hk.trans_le hn))
  rw [eq,eq',infimum,hinf]
  have ev : gamma k =ᶠ[atTop] guarantee k :=
    (eventually_ge_atTop k).mono fun n hn => (same_guarantee hk (hk.trans_le hn)).symm
  refine ⟨conv.congr' ev,rfl,?_,?_⟩
  · intro n hn
    rw [same_guarantee hk hn]
    exact strict n hn
  · intro n hn
    rw [same_guarantee hk (hk.trans_le hn)]
    exact bound n hn

theorem worst_cost (hk : 0 < k) :
    0.153+0.060/√k < √k*(1-sInf (guarantee k '' Set.Ioi 0)) := by
  have eq : guarantee k '' Set.Ioi 0 = gamma k '' Set.Ioi 0 :=
    Set.EqOn.image_eq (fun n hn => same_guarantee hk hn)
  rw [eq,(every_capacity hk).2.2.2.2]
  exact cost hk

#print axioms same_guarantee
#print axioms all_horizons
#print axioms worst_cost
end Selection.Horizons

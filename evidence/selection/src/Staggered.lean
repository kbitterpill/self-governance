import StaggerTransfer

/-!
# Staggered-time comparison, in the original zero-based column indexing

The input is a family of occupancy paths with integrable flows and a
bound on the coverage of the continuous policy. The output is one real
array, fixed before the rank and all switches are chosen. The separate
finite switch criterion can turn this array into a legal policy.
-/

noncomputable section
open MeasureTheory Set

namespace Selection.Midpoint

/-- The primitives used in the symmetric two-point argument are convex.
The proof uses comparison of the two adjacent slopes with F at their
common endpoint. -/
theorem primitive_convex {F : ℝ → ℝ} (hf : Continuous F) (hm : Monotone F) :
    ConvexOn ℝ univ (fun t : ℝ => ∫ x in (0:ℝ)..t, F x) := by
  rw [convexOn_iff_slope_mono_adjacent]
  refine ⟨convex_univ, ?_⟩
  intro x y z _ _ hxy hyz
  have diff (a b : ℝ) : (∫ t in (0:ℝ)..b, F t) - (∫ t in (0:ℝ)..a, F t)
                       = ∫ t in a..b, F t := by
    have eq := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)
    linarith
  have hleft : (∫ t in x..y, F t) ≤ ∫ _ in x..y, F y :=
    intervalIntegral.integral_mono_on hxy.le (hf.intervalIntegrable _ _)
      intervalIntegrable_const (fun _ hs => hm hs.2)
  have hright : (∫ _ in y..z, F y) ≤ ∫ t in y..z, F t :=
    intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const
      (hf.intervalIntegrable _ _) (fun _ hs => hm hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hleft hright
  rw [diff x y, diff y z]
  exact ((div_le_iff₀' (sub_pos.mpr hxy)).mpr hleft).trans
    ((le_div_iff₀' (sub_pos.mpr hyz)).mpr hright)

/-- Coverage using the flow of the (j+1)st acceptance and the
probability that exactly j slots have been used. -/
def continuousBound (k : ℕ) (U u : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    ∫ t in (0:ℝ)..1, min (u j t) (z*((if j = 0 then 1 else U (j-1) t) - U j t))

/-- Paper convention: A(i,j) is associated with more than j acceptances.
The predecessor of column zero is identically one. -/
def test (n k : ℕ) (A : ℕ → ℕ → ℝ) (p : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (A (l j) j +
    p * ∑ i ∈ Finset.Ico (l j) n,
      ((if j = 0 then 1 else A i (j-1)) - A i j))

def average (L : ℝ) (U : ℕ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  L * ∫ t in (edge L j i - half L)..(edge L j i + half L), U j t

private def shift (U : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  if j = 0 then (1:ℝ) else U (j-1) t

private theorem shift_next (U : ℕ → ℝ → ℝ) (j : ℕ) :
    shift U (j+1) = U j := by
  funext x
  simp [shift]

private theorem test_array {n k : ℕ} (P : Paths k) (L : ℝ) (hL : 0 < L)
    (p : ℝ) (l : ℕ → ℕ) :
    test n k (fun i j => P.array L i (j+1)) p l =
    switchValue n k (P.array L) p l := by
  unfold test switchValue
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero => simp [P.array_source hL]
  | succ j => simp

/-- The full path-to-array half-step transfer. No condition is imposed
on entries of A other than its construction and zero initial row.
The universal quantifiers for p and the switch sequence follow the
existential quantifier for the array. -/
theorem midpoint_transfer {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (U u : ℕ → ℝ → ℝ)
    (hcont : ∀ j < k, Continuous (U j))
    (hmono : ∀ j < k, Monotone (U j))
    (hbefore : ∀ j < k, ∀ t ≤ (0:ℝ), U j t = 0)
    (hafter : ∀ j < k, ∀ t ≥ (1:ℝ), U j t = U j 1)
    (horder : ∀ j < k, ∀ t, U j t ≤ if j = 0 then 1 else U (j-1) t)
    (hint : ∀ j < k, IntervalIntegrable (u j) volume 0 1)
    (hflow : ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1, (∫ s in (0:ℝ)..t, u j s) = U j t)
    (C : ℝ → ℝ) (hC : ∀ z ≥ (0:ℝ), C z ≤ continuousBound k U u z) :
    ∃ A : ℕ → ℕ → ℝ, (∀ j < k, A 0 j = 0) ∧
      (∀ i j, j < k → i ≠ 0 ∨ j ≠ 0 →
        A i j = average (scale n k) U i j) ∧
      ∀ p ∈ Icc (0:ℝ) 1, ∀ l : ℕ → ℕ,
        (∀ j, j+1 < k → l j ≤ l (j+1)) → (∀ j < k, l j ≤ n-k+j) →
        p * (k:ℝ)/2 + (1-p/2) * C (p*((n:ℝ) - (k:ℝ)/2)/(1-p/2)) ≤
          test n k A p l := by
  let P : Paths k := {
    U := shift U
    u := u
    source := fun t => by simp [shift]
    cont := by
      intro j hj
      cases j with
      | zero =>
        rw [show shift U 0 = (fun _ : ℝ => (1:ℝ)) by funext t; simp [shift]]
        exact continuous_const
      | succ j => rw [shift_next]; exact hcont j hj
    mono := by
      intro j hj
      cases j with
      | zero => exact fun _ _ _ => by simp [shift]
      | succ j => rw [shift_next]; exact hmono j hj
    before := by
      intro j hj t ht
      rw [shift_next]
      exact hbefore j hj t ht
    after := by
      intro j hj t ht
      cases j with
      | zero => simp [shift]
      | succ j => rw [shift_next]; exact hafter j hj t ht
    ordered := by
      intro j hj t
      rw [shift_next]
      exact horder j hj t
    integrable := hint
    primitive := by
      intro j hj t ht
      rw [shift_next]
      exact hflow j hj t ht
  }
  have hL := scale_pos hk hn
  refine ⟨fun i j => P.array (scale n k) i (j+1), fun j _ => P.array_zero _ j, ?_, ?_⟩
  · intro i j hj h
    change P.array (scale n k) i (j+1) = _
    rw [P.array_eq_raw hL hj h, Paths.raw, edge_left hL, edge_right hL]
    unfold average
    change (scale n k * ∫ t in _.._, shift U (j+1) t) = _
    rw [shift_next]
  · intro p hp l lmono ld
    rw [test_array P _ hL]
    have hq : 0 < 1-p/2 := by linarith [hp.2]
    have hz : 0 ≤ p*scale n k/(1-p/2) := div_nonneg (mul_nonneg hp.1 hL.le) hq.le
    have hcov : ∀ z, P.coverage z = continuousBound k U u z := by
      intro z
      simp only [P, Paths.coverage, Paths.part, Paths.branch, shift_next]
      rfl
    apply le_trans _ (P.midpoint hk hn hp.1 hp.2 ⟨lmono, ld⟩)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [hcov]
    exact hC _ hz

#print axioms Selection.Midpoint.primitive_convex
#print axioms Selection.Midpoint.Paths.midpoint
#print axioms Selection.Midpoint.midpoint_transfer

end Selection.Midpoint

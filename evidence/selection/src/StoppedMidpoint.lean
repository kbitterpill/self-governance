import StoppedFractions

/-!
# Midpoint comparison for the Poisson sum

After shifting the centers by half a step the kth cell ends at kx.
Only the finite integral up to that endpoint is needed.
-/

open Real Set Finset intervalIntegral
noncomputable section
namespace SelectionStop

private theorem bell_convex : ConvexOn ℝ (Ici 0) (bell 2.7 1) := by
  let g := bell 2.7 1
  let g' := fun v => -(2.7+1*v)*g v
  let g'' := fun v => ((2.7+v)^2-1)*g v
  have hd : ∀ v, HasDerivAt g (g' v) v := bell_deriv 2.7 1
  have he (v : ℝ) : HasDerivAt g' (g'' v) v := by
    have ha := ((((hasDerivAt_id' v).const_mul 1).const_add 2.7).neg).fun_mul (hd v)
    convert ha using 1 <;> try rfl
    unfold g'' g'
    simp only [Pi.neg_apply]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (0:ℝ))
    (bell_cont 2.7 1).continuousOn (fun v _ => (hd v).hasDerivWithinAt)
    (fun v _ => (he v).hasDerivWithinAt) ?_
  intro v hv
  have hv' : 0 ≤ v := interior_subset hv
  exact mul_nonneg (by nlinarith) (bell_positive _ _ _).le

private theorem cell {f : ℝ → ℝ} (hc : Continuous f) (hf : ConvexOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (b-a)*f ((a+b)/2) ≤ ∫ v in a..b, f v := by
  have hh : ∀ v ∈ Set.Icc a b, 2*f ((a+b)/2) ≤ f v + f (a+b-v) := by
    intro v hv
    have he := hf.2 (show v ∈ Set.Ici (0:ℝ) from ha.trans hv.1)
      (show a+b-v ∈ Ici (0:ℝ) from (show 0 ≤ a+b-v by linarith [hv.2]))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show 1/2*v+1/2*(a+b-v)=(a+b)/2 by ring] at he
    linarith only [he]
  have hh' : Continuous (fun v => f (a+b-v)) := by fun_prop
  have hi := integral_mono_on (μ := MeasureTheory.volume) hb
    (intervalIntegrable_const (c := 2*f ((a+b)/2)))
    ((hc.intervalIntegrable _ _).add (hh'.intervalIntegrable _ _)) hh
  rw [integral_const, smul_eq_mul, integral_add (hc.intervalIntegrable _ _)
    (hh'.intervalIntegrable _ _), integral_comp_sub_left, add_sub_cancel_right,
    add_sub_cancel_left] at hi
  linarith only [hi]

theorem midpoint_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ range k, x * bell 2.7 1 (((j:ℝ)+1/2)*x)) ≤ 0.332697 := by
  let a := fun j : ℕ => (j:ℝ)*x
  have hs : ∀ j ∈ range k, x * bell 2.7 1 (((j:ℝ)+1/2)*x) ≤
      ∫ v in a j..a (j+1), bell 2.7 1 v := by
    intro j _
    have h1 : a (j+1)-a j=x := by unfold a; push_cast; ring
    have h2 : (a j+a (j+1))/2=((j:ℝ)+1/2)*x := by unfold a; push_cast; ring
    have he := cell (bell_cont 2.7 1) bell_convex
      (show 0 ≤ a j by unfold a; positivity) (show a j ≤ a (j+1) by linarith)
    rw [h1,h2] at he
    exact he
  refine (sum_le_sum hs).trans ?_
  rw [sum_integral_adjacent_intervals (a := a) (fun _ _ => (bell_cont 2.7 1).intervalIntegrable _ _),
    show a 0=0 by simp [a]]
  exact integral_I (by unfold a; positivity)

end SelectionStop

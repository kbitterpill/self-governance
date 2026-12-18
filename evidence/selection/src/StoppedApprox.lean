import StoppedEnvelope

/-!
# Continuous lower estimate for the discrete rewards

At probability y choose the first floor(m y) labels. They deliver at
least w_m(y) times the negative entropy test, with 0 ≤ w_m ≤ 1 and
w_m(y) → 1 for every y > 0. This avoids a regularity requirement at 0,
where the limiting rank profile may contain a positive jump.
-/

open Real Filter Topology MeasureTheory
noncomputable section
namespace SelectionStop

def taper (m : ℕ) (y : ℝ) :=
  max 0 (1-2/((m:ℝ)*max y 0+1))

theorem taper_mem (m : ℕ) (y : ℝ) : taper m y ∈ Set.Icc (0:ℝ) 1 := by
  have hp := le_max_right y 0
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem taper_cont (m : ℕ) : Continuous (taper m) := by
  have h (y : ℝ) : (m:ℝ)*max y 0+1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) zero_lt_one).ne'
  unfold taper
  fun_prop

theorem taper_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun m => taper m y) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ) * max y 0 + 1) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (hy.trans_le (le_max_left _ _)))
  have hz : Tendsto (fun m : ℕ => (2:ℝ) / (↑m*max y 0+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  simpa only [taper,sub_zero,max_eq_right zero_le_one] using
    ((tendsto_const_nhds (x := (0:ℝ))).max (hz.const_sub 1))

theorem tapered_avg_limit (k r : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun m => betaAvg k r (fun y => taper m y*f y)) atTop (𝓝 (betaAvg k r f)) := by
  let s := Set.Ioc (0:ℝ) 1
  let μ := volume.restrict s
  let F := fun m y => taper m y*f y*betaDensity k r y
  let g := fun y => f y*betaDensity k r y
  have hg : Continuous g := hf.mul (betaDensity_cont _ _)
  have hF (m : ℕ) : Continuous (F m) :=
    ((taper_cont m).mul hf).mul (betaDensity_cont _ _)
  have hi : Integrable g μ := hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hd (m : ℕ) : ∀ᵐ y ∂μ, ‖F m y‖ ≤ ‖g y‖ := by
    apply Eventually.of_forall
    intro y
    rw [show F m y = taper m y * g y by dsimp only [F,g]; ring,norm_mul,
      Real.norm_of_nonneg (taper_mem m y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (taper_mem m y).2
  have hl : ∀ᵐ y ∂μ, Tendsto (fun m => F m y) atTop (𝓝 (g y)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with y hy
    simpa only [F,g,one_mul] using
      ((taper_limit hy.1).mul_const (f y)).mul_const (betaDensity k r y)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := g)
    (fun y => ‖g y‖) (fun m => (hF m).aestronglyMeasurable) hi.norm hd hl
  simp only [betaAvg,intervalIntegral.integral_of_le zero_le_one]
  exact hh

theorem floor_bounds {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    let l := ⌊(m:ℝ)*y⌋₊
    l ≤ m ∧ (l:ℝ)/m ≤ y ∧ taper m y*y ≤ (l:ℝ)/m ∧ (l=0 → taper m y=0) := by
  let l := ⌊(m:ℝ)*y⌋₊
  have hm' : (0:ℝ) < m := by positivity
  have hz := mul_nonneg hm'.le hy.1
  have hf : (l:ℝ) ≤ m*y := Nat.floor_le hz
  have hg : (m:ℝ)*y < l+1 := Nat.lt_floor_add_one _
  have hp : 0 < (m:ℝ)*y+1 := by linarith
  have hu : (m:ℝ)*y ≤ m := mul_le_of_le_one_right hm'.le hy.2
  refine ⟨by exact_mod_cast hf.trans hu, (div_le_iff₀ hm').mpr (by linarith), ?_, ?_⟩
  · rw [le_div_iff₀ hm',taper,max_eq_left hy.1]
    rcases le_total 0 (1-2/((m:ℝ)*y+1)) with ht|ht
    · rw [max_eq_right ht]
      have hx : 1 ≤ (m:ℝ)*y := by
        have := (div_le_iff₀ hp).mp (sub_nonneg.mp ht)
        linarith
      refine le_trans ?_ (show (m:ℝ)*y-1 ≤ ↑l by linarith)
      field_simp
      linarith
    · rw [max_eq_left ht,zero_mul,zero_mul]
      positivity
  · intro hl
    change l = 0 at hl
    rw [hl,Nat.cast_zero] at hg
    rw [taper,max_eq_left hy.1,max_eq_left]
    exact sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by linarith))

theorem stopped_lower {p a : ℝ} (hp : 0 < p) (hu : p < 1) (ha : 0 ≤ a)
    (k n : ℕ) {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    taper m y * (-test p a y) ≤
      (stoppedPotential hp hu.le ha).cumulative k n m ⌊(m:ℝ)*y⌋₊ := by
  let D := stoppedPotential hp hu.le ha
  let l := ⌊(m:ℝ)*y⌋₊
  obtain ⟨_,_,ht,hz⟩ := floor_bounds hm hy
  change _ ≤ D.cumulative k n m l
  rw [Potential.cumulative]
  split
  · rename_i he
    rw [hz he,zero_mul]
  · apply Finset.le_inf'
    intro s _
    have hl : -test p a y ≤ D.line s.1 s.2 y := by
      simp only [Potential.line,D,stoppedPotential]
      have hd := drift_bound hp hu a s.1 s.2 hy
      unfold drift at hd
      linarith only [hd]
    refine le_trans (mul_le_mul_of_nonneg_left hl (taper_mem m y).1) ?_
    unfold Potential.line
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr (D.time _ _)) (taper_mem m y).2)
      (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (D.slots _ _)))

end SelectionStop

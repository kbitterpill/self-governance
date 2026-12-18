import Upper
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PriceGrid
set_option maxHeartbeats 650000


def clip (q : ℕ) (x : ℝ) := max (R q) (min x 1)

lemma Rle (q : ℕ) : R q ≤ 1 := by rw [← fzero]; exact f_le_one (by positivity)

lemma root (q : ℕ) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) q, f q t = clip q x := by
  apply intermediate_value_Icc (f:=f q) (a:=(0:ℝ)) (b:=(q:ℝ))
    (by positivity) ((contf q).mono Icc_subset_Ici_self)
  rw [fzero,fmax]
  exact ⟨le_max_left _ _, max_le (Rle q) (min_le_right _ _)⟩

def point (q : ℕ) (x : ℝ) : ℝ := (root q x).choose

lemma pointMem (q : ℕ) (x : ℝ) : point q x ∈ Icc 0 (q:ℝ) := (root q x).choose_spec.1

lemma fpoint (q : ℕ) (x : ℝ) : f q (point q x) = clip q x := (root q x).choose_spec.2

lemma pointf {q : ℕ} {u : ℝ} (h : u ∈ Icc (0:ℝ) q) : point q (f q u) = u := by
  apply (strict_f q).injOn (pointMem _ _) h
  rw [fpoint, clip, min_eq_left (f_le_one h.2), max_eq_right]
  rw [←fzero]
  exact (strict_f q).monotoneOn (left_mem_Icc.mpr (by positivity)) h h.1

lemma pzero {q : ℕ} {y : ℝ} (hy : y ≤ R q) : point q y = 0 := by
  apply (strict_f q).injOn (pointMem _ _) (left_mem_Icc.mpr (by positivity))
  rw [fpoint, fzero, clip, max_eq_left ((min_le_left _ _).trans hy)]

lemma pmono (q : ℕ) : Monotone (point q) := by
  intro x y hxy
  by_contra! h
  have w := strict_f q (pointMem q y) (pointMem q x) h
  rw [fpoint,fpoint] at w
  exact not_lt.mpr (max_le_max le_rfl (min_le_min hxy le_rfl)) w


lemma contPoint (q : ℕ) : Continuous (point q) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx := pointMem q x
  have cc : Continuous (clip q) := continuous_const.max (continuous_id'.min continuous_const)
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro t ht
    by_cases hu : t < 0
    · exact Eventually.of_forall (fun y => hu.trans_le (pointMem q y).1)
    have j := strict_f q ⟨le_of_not_gt hu, ht.le.trans hx.2⟩ hx ht
    rw [fpoint] at j
    filter_upwards [cc.continuousAt.eventually (lt_mem_nhds j)] with y hy
    rw [←fpoint] at hy
    exact ((strict_f q).lt_iff_lt ⟨le_of_not_gt hu, ht.le.trans hx.2⟩ (pointMem q y)).mp hy
  · intro t ht
    by_cases hu : (q:ℝ) < t
    · exact Eventually.of_forall (fun y => (pointMem q y).2.trans_lt hu)
    have j := strict_f q hx ⟨hx.1.trans ht.le, le_of_not_gt hu⟩ ht
    rw [fpoint] at j
    filter_upwards [cc.continuousAt.eventually (gt_mem_nhds j)] with y hy
    rw [←fpoint] at hy
    exact ((strict_f q).lt_iff_lt (pointMem q y) ⟨hx.1.trans ht.le,le_of_not_gt hu⟩).mp hy

def theta (q : ℕ) (y : ℝ) := f q (↑q-point q y)
def rate (q : ℕ) (y : ℝ) := f q (↑q-point q y-1)
def value (q : ℕ) (y : ℝ) := ∫ x in (0:ℝ)..y, rate q x

lemma theta_good (q : ℕ) : Good (theta q) := by
  constructor
  · intro x _ y _ h
    apply mono_f
    · exact mem_Iic.mpr (sub_le_self _ (pointMem q y).1)
    · exact mem_Iic.mpr (sub_le_self _ (pointMem q x).1)
    exact sub_le_sub_left (pmono q h) _
  · intro y _
    have t := sub_le_self (q:ℝ) (pointMem q y).1
    exact ⟨nonneg_f q t, f_le_one t⟩

lemma contTheta (q : ℕ) : Continuous (theta q) := by
  have h : Continuous (fun y => (q:ℝ)-point q y) := continuous_const.sub (contPoint q)
  exact (contf q).comp_continuous h (fun y => sub_nonneg.mpr (pointMem q y).2)

lemma rateAnti (q : ℕ) : Antitone (rate q) := by
  intro x y h
  apply mono_f
  · exact mem_Iic.mpr (by linarith [(pointMem q y).1])
  · exact mem_Iic.mpr (by linarith [(pointMem q x).1])
  linarith [pmono q h]

lemma rate_mem (q : ℕ) (x : ℝ) : rate q x ∈ Icc (0:ℝ) 1 := by
  have h : (q:ℝ)-point q x-1 ≤ q := by linarith [(pointMem q x).1]
  exact ⟨nonneg_f q h, f_le_one h⟩

lemma contValue (q : ℕ) : Continuous (value q) :=
  intervalIntegral.continuous_primitive (fun _ _ => (rateAnti q).intervalIntegrable) 0

lemma theta_f {q : ℕ} {s : ℝ} (hs : s ∈ Icc 0 (q:ℝ)) :
    theta q (f q s) = f q (q-s) := by rw [theta,pointf hs]

lemma rate_f {q : ℕ} {s : ℝ} (hs : s ∈ Icc 0 (q:ℝ)) :
    rate q (f q s) = f q (q-s-1) := by rw [rate,pointf hs]

lemma theta_one {q : ℕ} {y : ℝ} (hy : y ≤ R q) : theta q y = 1 := by
  rw [theta,pzero hy, sub_zero, fmax]


lemma derivValue {q : ℕ} {s : ℝ} (hs : s ∈ Icc 0 (q:ℝ)) (h : (q:ℝ)-s ≠ 1) :
    HasDerivAt (value q) (rate q (f q s)) (f q s) := by
  apply intervalIntegral.integral_hasDerivAt_right (rateAnti q).intervalIntegrable
    (rateAnti q).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hc : Continuous (fun x => (q:ℝ)-point q x-1) :=
    (continuous_const.sub (contPoint q)).sub continuous_const
  change ContinuousAt (f q ∘ (fun x => (q:ℝ)-point q x-1)) (f q s)
  refine ContinuousAt.comp ?_ (hc.continuousAt (x:=f q s))
  simp only [pointf hs]
  rcases lt_or_gt_of_ne h with i|i
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [gt_mem_nhds (by linarith : (q:ℝ)-s-1 < 0)] with x hx
    exact (fneg q hx).symm
  · exact contAt (by linarith)

lemma difference (q : ℕ) (x y : ℝ) : value q y - value q x = ∫ t in x..y, rate q t := by
  unfold value
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((rateAnti q).intervalIntegrable (a:=0) (b:=x) (μ:=volume))
    ((rateAnti q).intervalIntegrable (a:=x) (b:=y))
  linarith

lemma valueMono (q : ℕ) : Monotone (value q) := by
  intro x y h
  apply sub_nonneg.mp
  rw [difference]
  exact intervalIntegral.integral_nonneg h (fun t _ => (rate_mem q t).1)

lemma tangent (q : ℕ) (x z : ℝ) :
    value q x ≤ value q z + rate q z * (x-z) := by
  have h : value q x - value q z ≤ rate q z * (x-z) := by
    rw [difference]
    rcases le_total z x with e|e
    · have w := intervalIntegral.integral_mono_on e (μ:=volume) (rateAnti q).intervalIntegrable
        (intervalIntegrable_const (c:=rate q z)) (fun t ht => rateAnti q ht.1)
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at w
      exact w
    · have w := intervalIntegral.integral_mono_on e (μ:=volume) (intervalIntegrable_const (c:=rate q z))
        (rateAnti q).intervalIntegrable (fun t ht => rateAnti q ht.2)
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at w
      rw [intervalIntegral.integral_symm]
      linarith
  linarith

end PriceGrid
end

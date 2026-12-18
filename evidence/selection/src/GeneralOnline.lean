import GeneralMax

/-!
# Bellman recursion for integrable real rewards

The decision is optional after every offer. The Bellman values are
stable under a change of the reward on the same probability space.
-/

open MeasureTheory
noncomputable section
namespace Selection.General

variable {Ω : Type*} [MeasurableSpace Ω]

def online (μ : Measure Ω) (X : Ω → ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | _+1,0 => 0
  | n+1,k+1 => ∫ ω, max (online μ X n (k+1)) (X ω + online μ X n k) ∂μ

def gap (μ : Measure Ω) (X Y : Ω → ℝ) := ∫ ω, |X ω-Y ω| ∂μ

variable {μ : Measure Ω} {X Y : Ω → ℝ}

theorem gap_nonneg (μ : Measure Ω) (X Y : Ω → ℝ) : 0 ≤ gap μ X Y :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem gap_symm (μ : Measure Ω) (X Y : Ω → ℝ) : gap μ X Y = gap μ Y X := by
  unfold gap
  simp only [abs_sub_comm]

theorem gap_int (hX : Integrable X μ) (hY : Integrable Y μ) :
    Integrable (fun ω => |X ω-Y ω|) μ := (hX.sub hY).abs

theorem gap_congr (h : X =ᵐ[μ] Y) : gap μ X Y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with ω hω
  simp [hω]

variable [IsProbabilityMeasure μ]

@[simp] theorem online_zero (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) :
    online μ X n 0 = 0 := by cases n <;> rw [online]

theorem payoff_int (hX : Integrable X μ) (a b : ℝ) :
    Integrable (fun ω => max a (X ω+b)) μ :=
  (integrable_const a).sup (hX.add (integrable_const b))

theorem online_nonneg (μ : Measure Ω) (X : Ω → ℝ) (n k : ℕ) :
    0 ≤ online μ X n k := by
  induction n generalizing k with
  | zero => rw [online]
  | succ n ih =>
    cases k with
    | zero => rw [online]
    | succ k =>
      rw [online]
      exact integral_nonneg (fun _ => (ih (k+1)).trans (le_max_left _ _))

theorem online_slots (hX : Integrable X μ) (n k : ℕ) :
    online μ X n k ≤ online μ X n (k+1) := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => rw [online]; exact online_nonneg _ _ _ _
    | succ k =>
      rw [online,online]
      exact integral_mono (payoff_int hX _ _) (payoff_int hX _ _)
        (fun _ => max_le_max (ih (k+1)) (add_le_add_right (ih k) _))

theorem online_pospart (hX : Integrable X μ) (n k : ℕ) :
    online μ (fun ω => max (X ω) 0) n k = online μ X n k := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [online,online,ih,ih]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      have hs := online_slots hX n k
      rcases le_total 0 (X ω) with h|h
      · simp only [max_eq_left h]
      · simp only [max_eq_right h,zero_add,max_eq_left hs,
          max_eq_left (show X ω+online μ X n k ≤ online μ X n (k+1) by linarith)]

theorem online_difference (hX : Integrable X μ) (hY : Integrable Y μ) (n k : ℕ) :
    online μ X n k - online μ Y n k ≤ n * gap μ X Y := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => simp only [online_zero,sub_self]; exact mul_nonneg (by positivity) (gap_nonneg _ _ _)
    | succ k =>
      let u := fun ω => max (online μ X n (k+1)) (X ω + online μ X n k)
      let v := fun ω => max (online μ Y n (k+1)) (Y ω + online μ Y n k)
      let e := fun ω => |X ω-Y ω|
      have hu : Integrable u μ := payoff_int hX _ _
      have hv : Integrable v μ := payoff_int hY _ _
      have he : Integrable e μ := gap_int hX hY
      have ht : ∀ ω, u ω - v ω ≤ e ω + n * gap μ X Y := by
        intro ω
        rw [sub_le_iff_le_add]
        apply max_le
        · have hh : online μ Y n (k+1) ≤ v ω := le_max_left _ _
          linarith only [hh, ih (k+1), show 0 ≤ e ω from abs_nonneg _]
        · have hh : Y ω + online μ Y n k ≤ v ω := le_max_right _ _
          linarith only [hh,ih k,show X ω-Y ω ≤ e ω from le_abs_self _]
      rw [online,online]
      have hh := integral_mono (hu.sub hv)
        (he.add (integrable_const (n*gap μ X Y))) ht
      simp only [Pi.add_apply, Pi.sub_apply] at hh
      rw [integral_sub hu hv, integral_add he (integrable_const _),integral_const] at hh
      change (∫ ω, u ω ∂μ) - (∫ ω, v ω ∂μ) ≤ _
      change (∫ ω, u ω ∂μ) - (∫ ω, v ω ∂μ) ≤
        gap μ X Y + μ.real Set.univ • (n*gap μ X Y) at hh
      rw [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hh

theorem online_stable (hX : Integrable X μ) (hY : Integrable Y μ) (n k : ℕ) :
    |online μ X n k - online μ Y n k| ≤ n * gap μ X Y := by
  rw [abs_sub_le_iff]
  exact ⟨online_difference hX hY _ _,by rw [gap_symm]; exact online_difference hY hX _ _⟩

end Selection.General

import GeneralMap

/-!
# Finite approximation in mean

A nonnegative value is rounded down to a multiple of 1/m and capped
at m. Every level, including the cap, is a finite label. Pointwise
convergence and domination by the original reward give L¹ convergence.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace Selection.General

def bucket (m j : ℕ) : Fin (m*m+1) :=
  ⟨min j (m*m),Nat.lt_succ_of_le (min_le_right _ _)⟩

def label (m : ℕ) (x : ℝ) := bucket m ⌊(m:ℝ)*x⌋₊

def amount (m : ℕ) (i : Fin (m*m+1)) : ℝ := (i.val:ℝ)/m

def rounded (m : ℕ) (x : ℝ) : ℝ := amount m (label m x)

theorem label_measurable (m : ℕ) : Measurable (label m) :=
  (measurable_of_countable (bucket m)).comp
    ((measurable_const.mul measurable_id').nat_floor)

theorem rounded_measurable (m : ℕ) : Measurable (rounded m) :=
  (measurable_of_finite (amount m)).comp (label_measurable m)

theorem amount_nonneg (m : ℕ) (i : Fin (m*m+1)) : 0 ≤ amount m i := by
  unfold amount
  positivity

theorem rounded_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : rounded m x ≤ x := by
  by_cases hz : m=0
  · subst m
    simpa [rounded,amount] using hx
  have hm : 0 < m := Nat.pos_of_ne_zero hz
  have hp := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx)
  rw [rounded,amount,div_le_iff₀ (by positivity),mul_comm x (m:ℝ)]
  exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) hp

theorem rounded_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m => rounded m x) atTop (𝓝 x) := by
  have h0 : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := h0.const_sub x
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall (fun m => rounded_le m hx))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)] with m hm hu
  have hm' : 0 < m := hm
  have ha : ⌊(m:ℝ)*x⌋₊ ≤ m*m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hb := Nat.lt_floor_add_one ((m:ℝ)*x)
  dsimp only [rounded,amount,label,bucket]
  rw [min_eq_left ha,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem rounded_int (hm : Measurable X) (hi : Integrable X μ) (hx : ∀ ω, 0 ≤ X ω) (m : ℕ) :
    Integrable (rounded m ∘ X) μ := by
  apply hi.mono' (((rounded_measurable m).comp hm).aestronglyMeasurable)
  exact Eventually.of_forall (fun ω => by
    change ‖amount m _‖ ≤ X ω
    rw [Real.norm_of_nonneg (amount_nonneg m _)]
    exact rounded_le m (hx ω))

theorem rounded_gap (hm : Measurable X) (hi : Integrable X μ) (hx : ∀ ω, 0 ≤ X ω) :
    Tendsto (fun m => gap μ (rounded m ∘ X) X) atTop (𝓝 0) := by
  let F := fun m ω => |rounded m (X ω)-X ω|
  have hf (m : ℕ) : Integrable (F m) μ := gap_int (rounded_int hm hi hx m) hi
  have hb (m : ℕ) : ∀ᵐ ω ∂μ, ‖F m ω‖ ≤ X ω := by
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (show 0 ≤ F m ω from abs_nonneg _)]
    rw [show F m ω=|rounded m (X ω)-X ω| from rfl,
      abs_of_nonpos (sub_nonpos.mpr (rounded_le m (hx ω)))]
    linarith only [show 0 ≤ rounded m (X ω) from amount_nonneg _ _]
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun m => F m ω) atTop (𝓝 (0:ℝ)) := by
    apply Eventually.of_forall
    intro ω
    simpa only [F,sub_self,abs_zero] using ((rounded_limit (hx ω)).sub_const (X ω)).abs
  have hh := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℝ)) X
    (fun m => (hf m).aestronglyMeasurable) hi hb ht
  rw [integral_zero] at hh
  exact hh

end Selection.General

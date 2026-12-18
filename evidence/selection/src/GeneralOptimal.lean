import GeneralEvaluation

/-!
# Attainment and optimality over measurable policies

The policy attaining the Bellman bound is deterministic. The upper
comparison permits randomized decisions depending on the whole
history, with a different future policy after each branch.
-/

open Real MeasureTheory Filter
noncomputable section
namespace Selection.General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {n k t : ℕ}

namespace Policy

def deterministic : {n k t : ℕ} → Policy Ω n k t → Prop
  | _,_,_,.done => True
  | _,_,_,.full => True
  | _,_,_,.decide q _ _ skip take =>
    (∀ z, q z=0 ∨ q z=1) ∧ skip.deterministic ∧ take.deterministic

theorem dominated (P : Policy Ω n k t) (hi : Integrable X μ) (h : Fin t → Ω) :
    P.expected μ X h ≤ online μ X n k := by
  induction P with
  | done => simp [expected,gain,online]
  | full => simp [expected,gain,online]
  | @decide n k t q hq hp skip take hs ht =>
    obtain ⟨hm,he⟩ := expected_step hi q hq hp skip take h
    rw [he,online]
    apply integral_mono hm (payoff_int hi _ _)
    intro x
    let B := max (online μ X n (k+1)) (X x + online μ X n k)
    have hl : skip.expected μ X (extend h x) ≤ B :=
      (hs (extend h x)).trans (le_max_left _ _)
    have hr : X x + take.expected μ X (extend h x) ≤ B :=
      (add_le_add_right (ht (extend h x)) (X x)).trans (le_max_right _ _)
    change mix q skip take μ X h x ≤ B
    unfold mix
    calc
      _ ≤ (1-q (h,x))*B+q (h,x)*B := add_le_add
          (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hp (h,x)).2))
          (mul_le_mul_of_nonneg_left hr (hp (h,x)).1)
      _ = _ := by ring

/-- At exceptional labels where a reward is only measurable up to
completion, use a measurable version to specify the decision. -/
def probability (hi : Integrable X μ) (n k t : ℕ) (z : (Fin t → Ω) × Ω) : ℝ :=
  if online μ X n (k+1) ≤ hi.aemeasurable.mk X z.2 + online μ X n k then 1 else 0

omit [IsProbabilityMeasure μ] in
theorem probability_measurable (hi : Integrable X μ) (n k t : ℕ) :
    Measurable (probability hi n k t) :=
  Measurable.ite (measurableSet_le measurable_const
    ((hi.aemeasurable.measurable_mk.comp measurable_snd).add measurable_const))
    measurable_const measurable_const

omit [IsProbabilityMeasure μ] in
theorem probability_mem (hi : Integrable X μ) (n k t : ℕ) (z : (Fin t → Ω) × Ω) :
    probability hi n k t z ∈ Set.Icc (0:ℝ) 1 := by
  unfold probability
  split <;> simp

/-- An explicit finite-horizon threshold policy. -/
def bellmanRule (hi : Integrable X μ) : (n k t : ℕ) → Policy Ω n k t
  | 0,_,_ => .done
  | _+1,0,_ => .full
  | n+1,k+1,t => .decide (probability hi n k t) (probability_measurable hi n k t)
      (probability_mem hi n k t) (bellmanRule hi n (k+1) (t+1)) (bellmanRule hi n k (t+1))

omit [IsProbabilityMeasure μ] in
theorem bellman_deterministic (hi : Integrable X μ) (n k t : ℕ) :
    (bellmanRule hi n k t).deterministic := by
  induction n generalizing k t with
  | zero => trivial
  | succ n ih =>
    cases k with
    | zero => trivial
    | succ k =>
      rw [bellmanRule,deterministic]
      refine ⟨?_,ih _ _,ih _ _⟩
      intro z
      unfold probability
      split <;> simp

theorem bellman_attains (hi : Integrable X μ) (n k : ℕ) (h : Fin t → Ω) :
    (bellmanRule hi n k t).expected μ X h = online μ X n k := by
  induction n generalizing k t with
  | zero => simp [bellmanRule,expected,gain,online]
  | succ n ih =>
    cases k with
    | zero => simp [bellmanRule,expected,gain,online]
    | succ k =>
      rw [bellmanRule,(expected_step hi _ _ _ _ _ _).2, online]
      apply integral_congr_ae
      filter_upwards [hi.aemeasurable.ae_eq_mk] with x hx
      simp only [mix,ih,probability,← hx]
      split
      next ha => simp [max_eq_right ha]
      next ha => simp [max_eq_left (le_of_not_ge ha)]

end Policy

/-- The agent starts with no observations. -/
def attainable (μ : Measure Ω) (X : Ω → ℝ) (n k : ℕ) : Set ℝ :=
  {v | ∃ P : Policy Ω n k 0, P.expected μ X Fin.elim0 = v}

theorem online_greatest (hi : Integrable X μ) (n k : ℕ) :
    IsGreatest (attainable μ X n k) (online μ X n k) := by
  refine ⟨⟨Policy.bellmanRule hi n k 0,Policy.bellman_attains hi n k Fin.elim0⟩,?_⟩
  rintro v ⟨P,rfl⟩
  exact P.dominated hi _

end Selection.General

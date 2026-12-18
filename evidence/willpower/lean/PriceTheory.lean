import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Bounds on the cost of self-control and the binary flag formula -/

open Finset

namespace PriceTheory

section Record

variable {Ω : Type*} [Fintype Ω]

/-- **Marginal price.** If no record is more than `Λ` times as likely after a lapse, any
withholding rule that deters a gap `m` forfeits at least `m / (Λ - 1)` on the path. -/
theorem price_lower_bound (P Q ρ : Ω → ℝ) (Λ m : ℝ)
    (hΛ : 1 < Λ) (hρ : ∀ ω, 0 ≤ ρ ω) (hLR : ∀ ω, Q ω ≤ Λ * P ω)
    (hIC : m ≤ ∑ ω, (Q ω - P ω) * ρ ω) :
    m / (Λ - 1) ≤ ∑ ω, P ω * ρ ω := by
  have h1 : ∑ ω, (Q ω - P ω) * ρ ω ≤ ∑ ω, (Λ - 1) * (P ω * ρ ω) := by
    apply Finset.sum_le_sum
    intro ω _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hLR ω)) (hρ ω)]
  rw [← Finset.mul_sum] at h1
  have hpos : 0 < Λ - 1 := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- **A lapse cannot cost more than the stake.** What is resisted plus what is forfeited on
average is at most the stake `R`. -/
theorem price_add_gap_le_stake (P Q ρ : Ω → ℝ) (R m : ℝ)
    (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) (hρR : ∀ ω, ρ ω ≤ R)
    (hIC : m ≤ ∑ ω, (Q ω - P ω) * ρ ω) :
    ∑ ω, P ω * ρ ω + m ≤ R := by
  have h1 : ∑ ω, Q ω * ρ ω ≤ ∑ ω, Q ω * R := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (hρR ω) (hQ ω)
  rw [← Finset.sum_mul, hQ1, one_mul] at h1
  have h2 : ∑ ω, (Q ω - P ω) * ρ ω = ∑ ω, Q ω * ρ ω - ∑ ω, P ω * ρ ω := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  linarith

/-- **Capacity.** No gap larger than the stake times the total variation distance between the
two laws can be deterred. -/
theorem gap_le_stake_mul_tv (P Q ρ : Ω → ℝ) (R m : ℝ)
    (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρR : ∀ ω, ρ ω ≤ R)
    (hIC : m ≤ ∑ ω, (Q ω - P ω) * ρ ω) :
    m ≤ R * ∑ ω, max (Q ω - P ω) 0 := by
  have h1 : ∑ ω, (Q ω - P ω) * ρ ω ≤ ∑ ω, R * max (Q ω - P ω) 0 := by
    apply Finset.sum_le_sum
    intro ω _
    rcases le_total (Q ω - P ω) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hρ0 ω)]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg h (sub_nonneg.mpr (hρR ω))]
  rw [← Finset.mul_sum] at h1
  linarith

/-- **The budget for a set of lapses, necessity.** Suppose the evidence never fires falsely: after
compliance the record is `ω₀` for sure.  Let `Q` be the law of the record after some set of
simultaneous lapses with total gap `m`.  Whatever is withheld, the set is deterred only if `m` is
at most the stake times the chance that the set leaves any trace. -/
theorem conclusive_budget_necessary [DecidableEq Ω] (Q ρ : Ω → ℝ) (ω₀ : Ω) (R m : ℝ)
    (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) (h0 : 0 ≤ ρ ω₀) (hρR : ∀ ω, ρ ω ≤ R)
    (hIC : m ≤ ∑ ω, Q ω * ρ ω - ρ ω₀) :
    m ≤ R * (1 - Q ω₀) := by
  have hsplit : ∑ ω, Q ω * ρ ω = Q ω₀ * ρ ω₀ + ∑ ω ∈ univ.erase ω₀, Q ω * ρ ω :=
    (Finset.add_sum_erase univ (fun ω => Q ω * ρ ω) (Finset.mem_univ ω₀)).symm
  have hsplit1 : ∑ ω, Q ω = Q ω₀ + ∑ ω ∈ univ.erase ω₀, Q ω :=
    (Finset.add_sum_erase univ (fun ω => Q ω) (Finset.mem_univ ω₀)).symm
  have hrest : ∑ ω ∈ univ.erase ω₀, Q ω * ρ ω ≤ ∑ ω ∈ univ.erase ω₀, Q ω * R := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (hρR ω) (hQ ω)
  rw [← Finset.sum_mul] at hrest
  have hY : ∑ ω ∈ univ.erase ω₀, Q ω = 1 - Q ω₀ := by linarith
  have hY0 : 0 ≤ ∑ ω ∈ univ.erase ω₀, Q ω := Finset.sum_nonneg (fun ω _ => hQ ω)
  rw [hY] at hrest hY0
  nlinarith [mul_nonneg hY0 h0]

/-- **The budget for a set of lapses, sufficiency.** Withholding the whole stake after any record
other than `ω₀` costs nothing on the path and deters every set of lapses up to that bound. -/
theorem conclusive_budget_sufficient [DecidableEq Ω] (Q : Ω → ℝ) (ω₀ : Ω) (R : ℝ)
    (hQ1 : ∑ ω, Q ω = 1) :
    ∑ ω, Q ω * (if ω = ω₀ then 0 else R) - (if ω₀ = ω₀ then (0 : ℝ) else R)
      = R * (1 - Q ω₀) := by
  have hsplit : ∑ ω, Q ω * (if ω = ω₀ then 0 else R)
      = Q ω₀ * (if ω₀ = ω₀ then 0 else R)
        + ∑ ω ∈ univ.erase ω₀, Q ω * (if ω = ω₀ then 0 else R) :=
    (Finset.add_sum_erase univ (fun ω => Q ω * (if ω = ω₀ then 0 else R))
      (Finset.mem_univ ω₀)).symm
  have hsplit1 : ∑ ω, Q ω = Q ω₀ + ∑ ω ∈ univ.erase ω₀, Q ω :=
    (Finset.add_sum_erase univ (fun ω => Q ω) (Finset.mem_univ ω₀)).symm
  have hrest : ∑ ω ∈ univ.erase ω₀, Q ω * (if ω = ω₀ then 0 else R)
      = ∑ ω ∈ univ.erase ω₀, Q ω * R := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [if_neg (Finset.ne_of_mem_erase hω)]
  rw [hsplit, hrest, ← Finset.sum_mul, if_pos rfl]
  have hY : ∑ ω ∈ univ.erase ω₀, Q ω = 1 - Q ω₀ := by linarith
  rw [hY]
  ring

end Record

section Flag

/-- **Price of a flag, lower bound.** The flag is up with chance `q` after compliance and `p`
after a lapse; `ρ₀`, `ρ₁` are withheld when it is down and up. -/
theorem flag_price_lower (q p m ρ₀ ρ₁ : ℝ) (hq : 0 ≤ q) (hqp : q < p) (h0 : 0 ≤ ρ₀)
    (hIC : m ≤ (p - q) * (ρ₁ - ρ₀)) :
    q / (p - q) * m ≤ q * ρ₁ + (1 - q) * ρ₀ := by
  have hΔ : 0 < p - q := sub_pos.mpr hqp
  have h1 : m / (p - q) ≤ ρ₁ - ρ₀ := by
    rw [div_le_iff₀ hΔ]
    linarith
  have h2 : q / (p - q) * m = q * (m / (p - q)) := by ring
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hq]

/-- **Capacity of a flag.** -/
theorem flag_capacity (q p m ρ₀ ρ₁ R : ℝ) (hqp : q < p) (h0 : 0 ≤ ρ₀) (h1 : ρ₁ ≤ R)
    (hIC : m ≤ (p - q) * (ρ₁ - ρ₀)) : m ≤ (p - q) * R := by
  have hΔ : 0 < p - q := sub_pos.mpr hqp
  nlinarith [mul_le_mul_of_nonneg_left (show ρ₁ - ρ₀ ≤ R by linarith) hΔ.le]

/-- **The price is attained.** Withholding `m / (p - q)` when the flag is up is feasible within
the stake, makes the self exactly indifferent, and costs `q / (p - q) * m`. -/
theorem flag_price_attained (q p m R : ℝ) (hqp : q < p) (hm : 0 ≤ m) (hcap : m ≤ (p - q) * R) :
    0 ≤ m / (p - q) ∧ m / (p - q) ≤ R ∧ (p - q) * (m / (p - q) - 0) = m
      ∧ q * (m / (p - q)) + (1 - q) * 0 = q / (p - q) * m := by
  have hΔ : 0 < p - q := sub_pos.mpr hqp
  have hne : p - q ≠ 0 := hΔ.ne'
  refine ⟨div_nonneg hm hΔ.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hΔ]
    linarith
  · field_simp
    ring
  · ring

end Flag

end PriceTheory

#print axioms PriceTheory.price_lower_bound
#print axioms PriceTheory.price_add_gap_le_stake
#print axioms PriceTheory.gap_le_stake_mul_tv
#print axioms PriceTheory.conclusive_budget_necessary
#print axioms PriceTheory.conclusive_budget_sufficient
#print axioms PriceTheory.flag_price_lower
#print axioms PriceTheory.flag_capacity
#print axioms PriceTheory.flag_price_attained

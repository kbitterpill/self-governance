import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Two private, normalized, additive reports on any finite common agenda.
The share is a deterministic fraction or an assignment probability.
Nothing here assumes a prior over reports.
-/
open Finset
noncomputable section
namespace Honest
variable {ι : Type*} [Fintype ι]

structure Report (ι : Type*) [Fintype ι] where
  val : ι → ℝ
  nn : ∀ i, 0 ≤ val i
  unit : ∑ i, val i = 1

def pay (p : Report ι) (x : ι → ℝ) := ∑ i, p.val i * x i
def rest (x : ι → ℝ) := fun i => 1 - x i
def Legal (x : ι → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def side (p q : Report ι) := fun i =>
  if q.val i < p.val i then (1 : ℝ) else if p.val i < q.val i then 0 else 1/2

lemma side_legal (p q : Report ι) : Legal (side p q) := by
  intro i
  unfold side
  split_ifs <;> norm_num

lemma side_flip (p q : Report ι) (i : ι) : side q p i = 1 - side p q i := by
  unfold side
  split_ifs <;> first | norm_num1; done | linarith

lemma pay_nonneg (p : Report ι) {x : ι → ℝ} (h : Legal x) : 0 ≤ pay p x :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (h i).1

lemma pay_le (p : Report ι) {x : ι → ℝ} (h : Legal x) : pay p x ≤ 1 := by
  calc
    _ ≤ ∑ i, p.val i := sum_le_sum fun i _ => mul_le_of_le_one_right (p.nn i) (h i).2
    _ = 1 := p.unit

lemma pay_rest (p : Report ι) (x : ι → ℝ) : pay p (rest x) = 1 - pay p x := by
  simp only [pay, rest, mul_sub, mul_one, sum_sub_distrib, p.unit]

def gap (p q : Report ι) := pay p (side p q) - pay q (side p q)

lemma best (p q : Report ι) {x : ι → ℝ} (h : Legal x) :
    pay p x - pay q x ≤ gap p q := by
  unfold gap pay
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hx := h i
  simp only [← sub_mul, side]
  split_ifs with h₁ h₂
  · exact mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr h₁.le)
  · exact mul_le_mul_of_nonpos_left hx.1 (sub_nonpos.mpr h₂.le)
  · have : p.val i = q.val i := by linarith
    rw [this, sub_self, zero_mul, zero_mul]

theorem first_best (p q : Report ι) :
    (pay p (side p q) + pay q (rest (side p q)) = 1 + gap p q) ∧
    (∀ x, Legal x → pay p x + pay q (rest x) ≤ 1 + gap p q) := by
  constructor
  · rw [pay_rest, gap]
    ring
  · intro x h
    rw [pay_rest]
    linarith [best p q h]

lemma gap_nn (p q : Report ι) : 0 ≤ gap p q := by
  have h := best p q (x := fun _ => 0) (by intro i; norm_num)
  simpa [pay] using h

lemma gap_symm (p q : Report ι) : gap q p = gap p q := by
  have h : side q p = rest (side p q) := funext (side_flip p q)
  rw [gap, gap, h, pay_rest, pay_rest]
  ring

def mid (p q : Report ι) := (pay p (side p q) + pay q (side p q)) / 2
def share (p q : Report ι) := fun i => 1/2 + gap p q * (side p q i - mid p q)

theorem full (p q : Report ι) : share q p = rest (share p q) := by
  have h : side q p = rest (side p q) := funext (side_flip p q)
  have hm : mid q p = 1 - mid p q := by
    rw [mid, mid, h, pay_rest, pay_rest]
    ring
  funext i
  simp only [share, rest, hm, gap_symm p q, side_flip p q i]
  ring

theorem feasible (p q : Report ι) : Legal (share p q) := by
  have h := side_legal p q
  have g := gap_nn p q
  have l : gap p q / 2 ≤ mid p q := by
    unfold gap mid
    linarith [pay_nonneg q h]
  have u : mid p q ≤ 1 - gap p q / 2 := by
    unfold gap mid
    linarith [pay_le p h]
  intro i
  unfold share
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left u g, mul_nonneg g (h i).1,
      sq_nonneg (1 - gap p q)]
  · nlinarith [mul_le_mul_of_nonneg_left l g, mul_le_mul_of_nonneg_left (h i).2 g,
      sq_nonneg (1 - gap p q)]

lemma payoff (p r q : Report ι) :
    pay p (share r q) = 1/2 + gap r q *
      ((pay p (side r q) - pay q (side r q)) - gap r q / 2) := by
  calc
    _ = (∑ i, p.val i) * (1/2 - gap r q * mid r q) + gap r q * pay p (side r q) := by
      unfold pay share
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [p.unit]; unfold mid gap; ring

theorem equal_gains (p q : Report ι) :
    pay p (share p q) = (1 + gap p q ^ 2) / 2 ∧
    pay q (rest (share p q)) = (1 + gap p q ^ 2) / 2 := by
  rw [← full, payoff, payoff]
  have h := gap_symm p q
  unfold gap at *
  constructor
  · ring
  · rw [h]; ring

theorem truthful (p q r : Report ι) :
    pay p (share r q) + (gap p q - gap r q)^2 / 2 ≤ pay p (share p q) := by
  rw [(equal_gains p q).1, payoff]
  nlinarith [mul_le_mul_of_nonneg_left (best p q (side_legal r q)) (gap_nn r q)]

theorem both_reports (p q r : Report ι) :
    pay p (share r q) ≤ pay p (share p q) ∧
    pay q (rest (share p r)) ≤ pay q (rest (share p q)) := by
  rw [← full, ← full]
  constructor
  · nlinarith [truthful p q r, sq_nonneg (gap p q - gap r q)]
  · nlinarith [truthful q p r, sq_nonneg (gap q p - gap r p)]

theorem welfare (p q : Report ι) :
    pay p (share p q) + pay q (rest (share p q)) -
      2 * (Real.sqrt 2 - 1) * (1 + gap p q) = (gap p q - (Real.sqrt 2 - 1))^2 := by
  rw [(equal_gains p q).1, (equal_gains p q).2]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

#print axioms Honest.feasible
#print axioms Honest.full
#print axioms Honest.first_best
#print axioms Honest.equal_gains
#print axioms Honest.both_reports
#print axioms Honest.welfare
end Honest

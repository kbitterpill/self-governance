import SampleTop

/-!
# Independent samples and the finite benchmark

The count polynomial is derived from the finite product of the
original atomic masses. No binomial approximation enters.
-/

noncomputable section
open Finset

namespace Selection.Midpoint

def binMass (n i : ℕ) (p : ℝ) : ℝ :=
  (n.choose i : ℝ) * p^i * (1-p)^(n-i)

def binExpectation (n : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), binMass n i p * g i

def binCount (n k : ℕ) (p : ℝ) : ℝ :=
  binExpectation n p (fun i => (min k i : ℕ))

private theorem bin_step (n i : ℕ) (hi : i ≤ n) (p : ℝ) :
    binMass (n+1) (i+1) p = p * binMass n i p + (1-p)*binMass n (i+1) p := by
  rcases hi.eq_or_lt with rfl | h
  · simp [binMass, Nat.choose_succ_self, pow_succ, mul_comm]
  · unfold binMass
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right,
        show n-i = n-(i+1)+1 by omega, pow_succ p, pow_succ (1-p)]
    ring

theorem bin_rec (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    binExpectation (n+1) p g =
      p * binExpectation n p (fun i => g (i+1)) + (1-p)*binExpectation n p g := by
  have hz : binMass (n+1) 0 p = (1-p)*binMass n 0 p := by
    simp [binMass, pow_succ, mul_comm]
  have tail : (∑ i ∈ range (n+1), binMass n (i+1) p * g (i+1)) +
      binMass n 0 p * g 0 = binExpectation n p g := by
    rw [sum_range_succ]
    have ht : binMass n (n+1) p = 0 := by simp [binMass, Nat.choose_succ_self]
    rw [ht, zero_mul, add_zero, binExpectation, sum_range_succ']
  change (∑ i ∈ range (n+1+1), binMass (n+1) i p * g i) = _
  rw [sum_range_succ', hz, ← tail, mul_add (1-p), ← mul_assoc, ← add_assoc]
  congr 1
  unfold binExpectation
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [bin_step n i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  ring

namespace Law

variable {ι : Type*} [Fintype ι] (D : Law ι)

def expectation (n : ℕ) (f : (Fin n → ι) → ℝ) :=
  ∑ sample : Fin n → ι, (∏ i, D.weight (sample i)) * f sample

def prophet (n k : ℕ) := D.expectation n (D.bestSum k)

private theorem expect_succ (n : ℕ) (f : (Fin (n+1) → ι) → ℝ) :
    D.expectation (n+1) f =
      ∑ x, D.weight x * D.expectation n (fun s => f (Fin.cons x s)) := by
  unfold expectation
  rw [← (Fin.consEquiv (n := n) (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [mul_assoc]
  rfl

private theorem count_succ (n r : ℕ) (x : ι) (sample : Fin n → ι) :
    (D.hits (n := n+1) (Fin.cons x sample) r univ).card =
    (if r < D.index x then 1 else 0) + (D.hits sample r univ).card := by
  unfold hits
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem two_branches (r : ℕ) (a b : ℝ) :
    (∑ x, D.weight x * (if r < D.index x then a else b)) =
    D.tailProb r * a + (1-D.tailProb r)*b := by
  calc
    _ = ∑ x, ((if r < D.index x then D.weight x else 0)*a +
               (D.weight x - (if r < D.index x then D.weight x else 0))*b) := by
      apply sum_congr rfl
      intro x _
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, D.total]
      rfl

/-- Every function of the layer hit count has its binomial expectation. -/
theorem count_expectation (n r : ℕ) (g : ℕ → ℝ) :
    D.expectation n (fun sample => g (D.hits sample r univ).card) =
      binExpectation n (D.tailProb r) g := by
  induction n generalizing g with
  | zero =>
    simp [expectation, hits, binExpectation, binMass]
  | succ n ih =>
    rw [D.expect_succ, bin_rec, ← D.two_branches]
    apply sum_congr rfl
    intro x _
    congr 1
    by_cases hx : r < D.index x
    · simp only [D.count_succ, if_pos hx, Nat.add_comm 1]
      exact ih (fun j => g (j+1))
    · simp only [D.count_succ, if_neg hx, Nat.zero_add]
      exact ih g

theorem prophet_layers (n k : ℕ) :
    D.prophet n k = D.layers.layerSum (binCount n k) := by
  unfold prophet expectation bestSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  change _ = D.layers.height r * binExpectation n (D.tailProb r)
    (fun i => (min k i : ℕ))
  rw [← D.count_expectation]
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  ring

end Law
end Selection.Midpoint

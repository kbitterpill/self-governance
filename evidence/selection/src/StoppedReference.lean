import StoppedCore

/-!
# Finite stopped reference experiment

The state consists of j remaining slots and n remaining trials.
Under the reference every open trial succeeds with probability p.
At termination the recorded magnitude is j+p n, since then j n=0.
-/

open Real Finset
noncomputable section
namespace SelectionStop

def bin (p : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j:ℝ) * p^j * (1-p)^(n-j)

/-- Shortfall portion, in the same order as the Poisson sum. -/
def unfilled (p a : ℝ) (j n : ℕ) : ℝ :=
  ∑ d ∈ range j, exp (-a*((d:ℝ)+1))*bin p n (j-(d+1))

/-- Contribution of the j-th success on or before the n-th trial. -/
def hit (p a : ℝ) : ℕ → ℕ → ℝ
  | 0,n => exp (-a*p*n)
  | _+1,0 => 0
  | j+1,n+1 => p * hit p a j n + (1-p)*hit p a (j+1) n
termination_by structural _ n => n

def reference (p a : ℝ) (j n : ℕ) := unfilled p a j n + hit p a j n

theorem bin_succ (p : ℝ) (n j : ℕ) :
    bin p (n+1) (j+1) = p*bin p n j + (1-p)*bin p n (j+1) := by
  rcases lt_trichotomy j n with h|rfl|h
  · unfold bin
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,
      show n-j=n-(j+1)+1 by omega,pow_succ p,pow_succ (1-p)]
    ring
  · simp [bin, Nat.choose_succ_self,pow_succ,mul_comm]
  · simp [bin, Nat.choose_eq_zero_of_lt h,
      Nat.choose_eq_zero_of_lt (by omega : n < j+1),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < j+1)]

theorem bin_zero (p : ℝ) (n : ℕ) : bin p n 0 = (1-p)^n := by simp [bin]

theorem unfilled_step (p a : ℝ) (j n : ℕ) :
    unfilled p a (j+1) (n+1) = p*unfilled p a j n+(1-p)*unfilled p a (j+1) n := by
  have hs (d : ℕ) (hd : d ∈ range j) :
      exp (-a*((d:ℝ)+1))*bin p (n+1) (j+1-(d+1)) =
      p*(exp (-a*((d:ℝ)+1))*bin p n (j-(d+1))) +
      (1-p)*(exp (-a*((d:ℝ)+1))*bin p n (j+1-(d+1))) := by
    have : d < j := mem_range.mp hd
    rw [show j+1-(d+1)=j-(d+1)+1 by omega,bin_succ]
    ring
  unfold unfilled
  rw [sum_range_succ, sum_range_succ (fun d => exp (-a*((d:ℝ)+1))*bin p n (j+1-(d+1))),
    sum_congr rfl hs, sum_add_distrib, ← mul_sum, ← mul_sum, Nat.sub_self,bin_zero,bin_zero,pow_succ]
  ring

theorem unfilled_end (p a : ℝ) (j : ℕ) :
    unfilled p a (j+1) 0 = exp (-a*((j:ℝ)+1)) := by
  unfold unfilled
  rw [sum_range_succ]
  have hz : (∑ d ∈ range j, exp (-a*((d:ℝ)+1))*bin p 0 (j+1-(d+1))) = 0 := by
    apply sum_eq_zero
    intro d hd
    have : d < j := mem_range.mp hd
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : 0 < j-d)]
  rw [hz,zero_add,Nat.sub_self,bin_zero,pow_zero,mul_one]

theorem ref_slots (p a : ℝ) (n : ℕ) :
    reference p a 0 n = exp (-a*p*n) := by simp [reference, unfilled,hit]

theorem ref_end (p a : ℝ) (j : ℕ) :
    reference p a j 0 = exp (-a*j) := by
  cases j with
  | zero => simp [ref_slots]
  | succ j => rw [reference, unfilled_end, hit, add_zero, Nat.cast_add,Nat.cast_one]

theorem ref_step (p a : ℝ) (j n : ℕ) :
    reference p a (j+1) (n+1) =
      p*reference p a j n + (1-p)*reference p a (j+1) n := by
  unfold reference
  rw [unfilled_step,hit]
  ring

theorem ref_pos {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (a : ℝ) (j n : ℕ) :
    0 < reference p a j n := by
  induction n generalizing j with
  | zero => rw [ref_end]; positivity
  | succ n ih =>
    cases j with
    | zero => rw [ref_slots]; positivity
    | succ j =>
      rw [ref_step]
      exact add_pos_of_pos_of_nonneg (mul_pos hp (ih j))
        (mul_nonneg (sub_nonneg.mpr hu) (ih (j+1)).le)

/-- The finite difference quotient converges to 1-a. -/
def discount (p a : ℝ) := 1 + (exp (-a*p)-1)/p

/-- A recurrence in capacity, with the horizon held fixed. This lets
the hitting-time transform converge without a weak-convergence lemma. -/
theorem hit_capacity {p : ℝ} (hp : 0 < p) (a : ℝ) (j n : ℕ) :
    hit p a j n = bin p n j + discount p a * hit p a (j+1) n := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [hit,bin]
  | succ n ih =>
    cases j with
    | zero =>
      have hi := ih 0
      rw [hit,hit,hit,bin_zero,Nat.cast_add,Nat.cast_one,pow_succ]
      rw [hit,bin_zero] at hi
      rw [show -a*p*((n:ℝ)+1)= -a*p*n+ -a*p by ring, Real.exp_add]
      have he : discount p a * p = p+exp (-a*p)-1 := by unfold discount; field_simp; ring
      linear_combination (1-p)*hi - exp (-a*p*n)*he
    | succ j =>
      rw [hit,hit,bin_succ]
      linear_combination p*ih j + (1-p)*ih (j+1)

end SelectionStop

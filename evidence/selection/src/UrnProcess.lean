import UrnCorrection

/-!
# A finite urn with sampling without replacement

The law of the number of marks in s draws follows the same recursion
as drawing the next ticket with the current remaining fraction marked.
-/

open Finset
noncomputable section
namespace SelectionUrn

/-- Count mass after s draws, indexed over 0 ≤ j ≤ K. -/
def prefixMass (N K s j : ℕ) : ℝ :=
  (s.choose j:ℝ) * (N-s).choose (K-j) / N.choose K

/-- The next success probability on the support at time s < N. -/
def cutoff (N K s j : ℕ) : ℝ :=
  ((K:ℝ)-j) / ((N:ℝ)-s)

/-- Expectation under the count distribution at time s. -/
def avg (N K s : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (K+1), f j * prefixMass N K s j

theorem prefixMass_nonneg (N K s j : ℕ) : 0 ≤ prefixMass N K s j := by
  unfold prefixMass
  positivity

theorem prefixMass_total {N K s : ℕ} (h : K ≤ N) (hs : s ≤ N) :
    ∑ j ∈ range (K+1), prefixMass N K s j = 1 := by
  simp only [prefixMass, ← sum_div, ← Nat.cast_mul, ← Nat.cast_sum,
      split_choose, Nat.add_sub_of_le hs]
  exact div_self (by exact_mod_cast (Nat.choose_pos h).ne')

theorem cutoff_support {N K s j : ℕ} (hs : s < N) (hj : j ≤ K)
    (hp : prefixMass N K s j ≠ 0) :
    j ≤ s ∧ 0 ≤ cutoff N K s j ∧ cutoff N K s j ≤ 1 := by
  have hjs : j ≤ s := by
    by_contra! h
    exact hp (by simp [prefixMass, Nat.choose_eq_zero_of_lt h])
  have hr : K-j ≤ N-s := by
    by_contra! h
    exact hp (by simp [prefixMass, Nat.choose_eq_zero_of_lt h])
  have hd : (0:ℝ) < (N-s:ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  have hj' : (0:ℝ) ≤ (K-j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj)
  refine ⟨hjs, div_nonneg hj' hd.le, (div_le_one hd).mpr ?_⟩
  rw [← Nat.cast_sub hj, ← Nat.cast_sub hs.le]
  exact_mod_cast hr

theorem avg_zero {N K : ℕ} (h : K ≤ N) (f : ℕ → ℝ) :
    avg N K 0 f = f 0 := by
  have hp : (N.choose K:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [avg, sum_range_succ']
  simp [prefixMass, hp]

theorem avg_const {N K s : ℕ} (h : K ≤ N) (hs : s ≤ N) (c : ℝ) :
    avg N K s (fun _ => c) = c := by
  rw [avg, ← mul_sum, prefixMass_total h hs, mul_one]

theorem avg_sub (N K s : ℕ) (f g : ℕ → ℝ) :
    avg N K s (fun j => f j - g j) = avg N K s f - avg N K s g := by
  simp only [avg, sub_mul, sum_sub_distrib]

theorem avg_mul (N K s : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg N K s (fun j => c * f j) = c * avg N K s f := by
  simp only [avg, mul_sum, mul_assoc]

theorem avg_le {N K s : ℕ} {f g : ℕ → ℝ}
    (h : ∀ j, j ≤ K → prefixMass N K s j ≠ 0 → f j ≤ g j) :
    avg N K s f ≤ avg N K s g := by
  apply sum_le_sum
  intro j hj
  by_cases hp : prefixMass N K s j = 0
  · simp [hp]
  · exact mul_le_mul_of_nonneg_right (h j (Nat.le_of_lt_succ (mem_range.mp hj)) hp)
      (prefixMass_nonneg _ _ _ _)

theorem prefixMass_half (n k j : ℕ) :
    prefixMass (2*n) (2*k) n j = countProb n k j := by
  simp [prefixMass, countProb, show 2*n-n=n by omega]

private theorem choose_miss (m a : ℕ) :
    ((m:ℝ)+1-a) * (m+1).choose a = ((m:ℝ)+1) * m.choose a := by
  by_cases ha : a ≤ m+1
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_sub ha, mul_comm, mul_comm (↑(m+1):ℝ)]
    exact_mod_cast (Nat.choose_mul_succ_eq m a).symm
  · simp [Nat.choose_eq_zero_of_lt (show m < a by omega),
          Nat.choose_eq_zero_of_lt (show m+1 < a by omega)]

theorem miss_mass {N K s j : ℕ} (hs : s < N) (hj : j ≤ K) :
    (1-cutoff N K s j) * prefixMass N K s j =
      (s.choose j:ℝ) * (N-(s+1)).choose (K-j) / N.choose K := by
  have hc := choose_miss (N-(s+1)) (K-j)
  rw [show N-(s+1)+1=N-s by omega, Nat.cast_sub hj,
      Nat.cast_sub (show s+1 ≤ N by omega), Nat.cast_add, Nat.cast_one,
      show (N:ℝ)-(s+1:ℝ)+1=(N-s:ℝ) by ring] at hc
  have hn : (0:ℝ) < (N-s:ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  unfold cutoff prefixMass
  rw [← mul_div_assoc]
  congr 1
  field_simp
  linear_combination (s.choose j:ℝ) * hc

theorem hit_mass {N K s j : ℕ} (hs : s < N) (hj : j < K) :
    cutoff N K s j * prefixMass N K s j =
      (s.choose j:ℝ) * (N-(s+1)).choose (K-(j+1)) / N.choose K := by
  have hc : ((↑(N-(s+1)):ℝ)+1) * (N-(s+1)).choose (K-(j+1)) =
      ((N-(s+1)+1).choose (K-(j+1)+1):ℝ) * ((↑(K-(j+1)):ℝ)+1) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq (N-(s+1)) (K-(j+1))
  rw [show N-(s+1)+1=N-s by omega, show K-(j+1)+1=K-j by omega,
      Nat.cast_sub (show s+1 ≤ N by omega), Nat.cast_sub (show j+1 ≤ K by omega),
      Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  have hn : (0:ℝ) < (N-s:ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  unfold cutoff prefixMass
  rw [← mul_div_assoc]
  congr 1
  field_simp
  linear_combination -(s.choose j:ℝ) * hc

/-- Discrete expectation recursion for every statistic of the count. -/
theorem avg_step {N K s : ℕ} (hs : s < N) (f : ℕ → ℝ) :
    avg N K (s+1) f - avg N K s f =
      avg N K s (fun j => (f (j+1)-f j) * cutoff N K s j) := by
  have hm : prefixMass N K (s+1) 0 =
      (1-cutoff N K s 0) * prefixMass N K s 0 := by
    rw [miss_mass hs (Nat.zero_le K)]
    simp [prefixMass]
  have hstep (j : ℕ) (hj : j < K) : prefixMass N K (s+1) (j+1) =
      cutoff N K s j * prefixMass N K s j +
      (1-cutoff N K s (j+1)) * prefixMass N K s (j+1) := by
    rw [hit_mass hs hj, miss_mass hs hj]
    unfold prefixMass
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  let g := fun j => f j * ((1-cutoff N K s j) * prefixMass N K s j)
  let b := fun j => f (j+1) * (cutoff N K s j * prefixMass N K s j)
  have hb : b K = 0 := by simp [b, cutoff]
  have hs' : avg N K (s+1) f =
      (∑ j ∈ range (K+1), b j) + ∑ j ∈ range (K+1), g j := by
    rw [avg, sum_range_succ', hm, sum_range_succ b, hb, add_zero, sum_range_succ' g,
        ← add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hstep j (mem_range.mp hj), mul_add]
  rw [hs', ← sum_add_distrib, avg, ← sum_sub_distrib, avg]
  apply sum_congr rfl
  intro j _
  dsimp only [b,g]
  ring

end SelectionUrn

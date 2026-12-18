import CountCross

/-!
# Clipped expectations in terms of boundary masses and lower tails
-/
open Real Finset
noncomputable section
namespace SelectionCounts

def clipped (k : ℕ) (y : ℝ) :=
  (k:ℝ) - ∑ i ∈ range k, pm i y*((k:ℝ)-i)

private theorem weighted_bin {n k : ℕ} (h : k ≤ n) (p : ℝ) :
    (∑ i ∈ range (k+1), i*mass n i p) =
    n*p*(∑ i ∈ range (k+1), mass n i p) - p*((n:ℝ)-k)*mass n k p := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    have hk : k < n := by omega
    have hc : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have step : (1-p)*((k:ℝ)+1)*mass n (k+1) p = p*((n:ℝ)-k)*mass n k p := by
      unfold mass
      rw [show n-k=n-(k+1)+1 by omega,pow_succ (1-p),pow_succ p]
      linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p)) * hc
    rw [sum_range_succ, sum_range_succ (fun i => mass n i p) (k+1), ih hk.le, Nat.cast_succ]
    linear_combination step

private theorem weighted_poisson (k : ℕ) (y : ℝ) :
    (∑ i ∈ range (k+1), i*pm i y) = y*(pcdf k y-pm k y) := by
  induction k with
  | zero => simp [pcdf]
  | succ k ih =>
    have step : ((k+1:ℕ):ℝ) * pm (k+1) y = y*pm k y := by
      unfold pm
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      have := Nat.factorial_pos k
      field_simp
    have he : pcdf (k+1) y = pcdf k y + pm (k+1) y := sum_range_succ _ _
    rw [sum_range_succ,ih,step,he]
    ring

theorem clipped_formula (k : ℕ) (y : ℝ) :
    clipped k y = y*(pcdf k y-pm k y)+k*(1-pcdf k y) := by
  have he : (∑ i ∈ range k, ((k:ℝ)-i)*pm i y) =
      ∑ i ∈ range (k+1), ((k:ℝ)-i)*pm i y := by rw [sum_range_succ]; ring
  unfold clipped
  simp only [mul_comm (pm _ y)]
  rw [he, show (∑ i ∈ range (k+1), ((k:ℝ)-i)*pm i y) =
      k*pcdf k y - (∑ i ∈ range (k+1), i*pm i y) from by
        simp only [pcdf,sub_mul,sum_sub_distrib,mul_sum]]
  rw [weighted_poisson]
  ring

theorem benchmark_formula {n k : ℕ} (h : k ≤ n) (p : ℝ) :
    benchmark n k p = n*p*cdf n k p - p*((n:ℝ)-k)*mass n k p+k*(1-cdf n k p) := by
  have hc : (∑ i ∈ range (n+1), mass n i p)*k = (k:ℝ) := by
    simpa [bern] using congrArg (fun t : ℝ => t*k) (bern_const n 1 p)
  have hg : benchmark n k p =
      (∑ i ∈ range (n+1), mass n i p)*k -
       ∑ i ∈ range (n+1), mass n i p * (k - (min k i:ℕ):ℝ) := by
    unfold benchmark bern
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have ht : (∑ i ∈ range (k+1), mass n i p * (k-(min k i:ℕ):ℝ)) =
      ∑ i ∈ range (n+1), mass n i p * (k-(min k i:ℕ):ℝ) := by
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    have hi' := not_lt.mp (mt mem_range.mpr hi)
    simp [min_eq_left (show k ≤ i by omega)]
  have ht' : (∑ i ∈ range (k+1), mass n i p * (k-(min k i:ℕ):ℝ)) =
      (∑ i ∈ range (k+1), mass n i p)*k - ∑ i ∈ range (k+1), i*mass n i p := by
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [min_eq_right (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  rw [hg,hc,← ht,ht',weighted_bin h,cdf_sum h]
  ring

def widthClip (n k : ℕ) (y : ℝ) :=
  (1+y/width n k)*benchmark n k (rate n k y) - frac n k*y

/-- The quantity in (M5), on the positive interval. -/
def diff (n k : ℕ) (y : ℝ) := (widthClip n k y - clipped k y)/y

theorem diff_eq {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) :
    diff n k y = pm k y-scaled n k y+(1-k/y)*gap n k y := by
  have hm := width_pos h
  unfold diff widthClip
  rw [benchmark_formula h.le, clipped_formula]
  unfold scaled frac gap
  generalize mass n k (rate n k y) = B
  generalize cdf n k (rate n k y) = C
  unfold rate
  field_simp
  unfold width
  ring

end SelectionCounts

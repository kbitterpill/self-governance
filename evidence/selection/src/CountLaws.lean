import CountsBase

/-!
# Count distributions, recurrences and derivatives
-/
open Real Finset Filter Topology Set
noncomputable section
namespace SelectionCounts

def cdf (n k : ℕ) := bern n (below (k+1))

def pm (k : ℕ) (y : ℝ) : ℝ := exp (-y) * y^k / k.factorial

def pcdf (k : ℕ) (y : ℝ) : ℝ := ∑ j ∈ range (k+1), pm j y

def width (n k : ℕ) : ℝ := 2*n - (k:ℝ)

def rate (n k : ℕ) (y : ℝ) := 2*y/(width n k+y)

/-- The difference F−G of strict upper tails, expressed in lower tails. -/
def gap (n k : ℕ) (y : ℝ) := cdf n k (rate n k y) - pcdf k y

theorem width_eq {n k : ℕ} (h : k ≤ n) :
    width n k = k + 2*(↑(n-k):ℝ) := by
  rw [width,Nat.cast_sub h]; ring

theorem width_lt {n k : ℕ} (h : k < n) : (k:ℝ)+2 ≤ width n k := by
  have l : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast h
  unfold width
  linarith

theorem width_pos {n k : ℕ} (h : k < n) : 0 < width n k :=
  lt_of_lt_of_le (by positivity) (width_lt h)

theorem rate_pos {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 < y) :
    0 < rate n k y := by
  have := width_pos h
  unfold rate
  positivity

theorem rate_lt {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 ≤ y) (hm : y < width n k) :
    rate n k y < 1 := by
  have := width_pos h
  rw [rate, div_lt_one (by positivity)]
  linarith

theorem rate_at_zero {n k : ℕ} : rate n k 0 = 0 := by simp [rate]

theorem rate_at_width {n k : ℕ} (h : k < n) : rate n k (width n k) = 1 := by
  have := width_pos h
  rw [rate,two_mul,div_self (by positivity)]

theorem rate_deriv {n k : ℕ} (h : k < n) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (rate n k) (2*width n k/(width n k+y)^2) y := by
  have := width_pos h
  have hr := ((hasDerivAt_id' y).const_mul 2).div ((hasDerivAt_id' y).const_add (width n k))
    (by dsimp; positivity)
  convert hr using 1 <;> try rfl
  ring

theorem cdf_sum {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    cdf n k p = ∑ j ∈ range (k+1), mass n j p := by
  unfold cdf bern
  rw [← sum_range_add_sum_Ico (fun j => mass n j p * below (k+1) j) (Nat.succ_le_succ hk)]
  have ht : (∑ j ∈ Finset.Ico (k+1) (n+1), mass n j p * below (k+1) j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [below, not_lt.mpr (mem_Ico.mp hj).1]
  rw [ht,add_zero]
  apply sum_congr rfl
  intro j hj
  simp [below, mem_range.mp hj]

theorem cdf_step {n k : ℕ} (h : k ≤ n) (p : ℝ) :
    cdf (n+1) k p = cdf n k p - p * mass n k p := by
  have hf : (fun i => below (k+1) (i+1)) =
      (fun i => below (k+1) i - (if i=k then (1:ℝ) else 0)) := by
    funext i
    unfold below
    split_ifs <;> norm_num <;> omega
  unfold cdf
  rw [bern_succ,hf,bern_sub,bern_spike h]
  ring

theorem cdf_deriv_succ {n k : ℕ} (h : k ≤ n) (p : ℝ) :
    HasDerivAt (cdf (n+1) k) (-((n:ℝ)+1)*mass n k p) p := by
  have hf : (fun i => below (k+1) (i+1) - below (k+1) i) =
      (fun i => 0 - (if i=k then (1:ℝ) else 0)) := by
    funext i
    unfold below
    split_ifs <;> norm_num <;> omega
  have hd := bern_deriv n (below (k+1)) p
  rw [hf,bern_sub,bern_const,bern_spike h] at hd
  convert hd using 1 <;> try rfl
  ring

theorem cdf_cont {n k : ℕ} (h : k < n) : Continuous (cdf n k) := by
  cases n with
  | zero => omega
  | succ n => exact continuous_iff_continuousAt.mpr fun p =>
      (cdf_deriv_succ (by omega : k ≤ n) p).continuousAt

theorem mass_pos {n k : ℕ} (h : k ≤ n) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < mass n k p := by
  have hC := Nat.choose_pos h
  have hq := sub_pos.mpr h1
  unfold mass
  positivity

theorem pm_pos (k : ℕ) {y : ℝ} (h : 0 < y) : 0 < pm k y := by
  have := Nat.factorial_pos k
  unfold pm
  positivity

theorem pm_deriv_succ (k : ℕ) (y : ℝ) :
    HasDerivAt (pm (k+1)) (pm k y - pm (k+1) y) y := by
  have hd := (((hasDerivAt_id' y).neg.exp).fun_mul
    (hasDerivAt_pow (k+1) y)).div_const ((k+1).factorial:ℝ)
  convert hd using 1 <;> try rfl
  have := Nat.factorial_pos k
  simp only [Pi.neg_apply,pm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
  field_simp
  ring

theorem pcdf_deriv (k : ℕ) (y : ℝ) :
    HasDerivAt (pcdf k) (-pm k y) y := by
  induction k with
  | zero =>
    have hc : pcdf 0 = fun x => exp (-x) := by
      ext x
      simp [pcdf,pm]
    rw [hc]
    simpa [pm] using ((hasDerivAt_id' y).neg.exp)
  | succ k ih =>
    have hc : pcdf (k+1) = fun x => pcdf k x + pm (k+1) x := by
      ext x
      simp only [pcdf,sum_range_succ]
    rw [hc]
    convert ih.fun_add (pm_deriv_succ k y) using 1 <;> try rfl
    ring

theorem pcdf_zero (k : ℕ) : pcdf k 0 = 1 := by
  induction k with
  | zero => simp [pcdf,pm]
  | succ k ih =>
    rw [pcdf,sum_range_succ,show pm (k+1) 0=0 by simp [pm],add_zero]
    exact ih

theorem pcdf_pos (k : ℕ) {y : ℝ} (h : 0 < y) : 0 < pcdf k y := by
  apply sum_pos (fun j _ => pm_pos j h)
  exact ⟨k,mem_range.mpr (by omega)⟩

theorem gap_cont {n k : ℕ} (h : k < n) :
    ContinuousOn (gap n k) (Icc 0 (width n k)) := by
  intro y hy
  exact (((cdf_cont h).continuousAt.comp (rate_deriv h hy.1).continuousAt).sub
    (pcdf_deriv k y).continuousAt).continuousWithinAt

theorem gap_zero (n k : ℕ) : gap n k 0 = 0 := by
  simp [gap,pcdf_zero,rate_at_zero,cdf,bern_zero,below]

theorem gap_end {n k : ℕ} (h : k < n) : gap n k (width n k) < 0 := by
  have hp := pcdf_pos k (width_pos h)
  simp only [gap,rate_at_width h,cdf,bern_one,below,if_neg (by omega : ¬ n < k+1)]
  linarith

end SelectionCounts

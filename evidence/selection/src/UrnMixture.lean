import UrnStandardized
import UrnPrimitives

/-!
# Uniformly sampled cutoff

The bounds 0.194 and 0.225 hold for the full mixture over the n
positions and the finite count law at each position.
-/

open Finset Real
noncomputable section
namespace SelectionUrn

def mix (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ s ∈ range n, urnAvg n k s (fun j => f (zScore n k s j))) / n

theorem mix_const {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (c : ℝ) :
    mix n k (fun _ => c) = c := by
  have hs : ∀ s ∈ range n, urnAvg n k s (fun _ => c) = c := by
    intro s hs
    have ht : s < n := mem_range.mp hs
    exact avg_const (by omega) (by omega) c
  rw [mix, sum_congr rfl hs, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem mix_add (n k : ℕ) (f g : ℝ → ℝ) :
    mix n k (fun z => f z + g z) = mix n k f + mix n k g := by
  simp only [mix, urnAvg, avg_add, sum_add_distrib, add_div]

theorem mix_mul (n k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    mix n k (fun z => c * f z) = c * mix n k f := by
  simp only [mix, urnAvg, avg_mul, ← mul_sum, mul_div_assoc]

theorem mix_le (n k : ℕ) {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) :
    mix n k f ≤ mix n k g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun _ _ => avg_le (fun _ _ _ => h _))

theorem mix_mean (n k : ℕ) : mix n k (fun z => z) = 0 := by
  have hz : ∀ s ∈ range n, urnAvg n k s (zScore n k s) = 0 :=
    fun _ hs => z_mean (mem_range.mp hs)
  rw [mix, sum_congr rfl hz, sum_const_zero, zero_div]

private theorem rescaled {n s : ℕ} (hs : s < n) :
    0 ≤ vScore n s ∧ vScore n s ≤ Grid.u (Grid.node n s) / 2 ∧
    vScore n s / (2 - (s:ℝ)/n)^2 ≤ Grid.w (Grid.node n s) / 2 := by
  have hn : 0 < n := by omega
  have hd := Grid.den_pos hn
  have hx := Grid.node_mem hs
  have ht : (s:ℝ)/n ≤ Grid.node n s := by
    unfold Grid.node
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith only [Nat.cast_nonneg (α := ℝ) s]
  have hy : 0 < 2 - Grid.node n s := by linarith [hx.2]
  have hz : 0 < 2 - (s:ℝ)/n := by linarith
  have id : vScore n s = Grid.node n s / (2 - (s:ℝ)/n) / 2 := by
    have hb : (0:ℝ) < 2*n-(s:ℝ) := sub_pos.mpr (by exact_mod_cast (show s < 2*n by omega))
    rw [vScore, Grid.node, show 2-(s:ℝ)/n=(2*n-s:ℝ)/n by field_simp]
    field_simp
  rw [id]
  refine ⟨div_nonneg (div_nonneg hx.1 hz.le) (by norm_num), ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hx.1 hy (by linarith)) (by norm_num)
  · rw [div_right_comm, div_div (Grid.node n s), Grid.w, show (2-(s:ℝ)/n) * (2-(s:ℝ)/n)^2 = (2-(s:ℝ)/n)^3 by ring]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_left hx.1 (by positivity)
    exact pow_le_pow_left₀ hy.le (by linarith) 3

theorem mix_second {n k : ℕ} (hk : 0 < k) (h : k < n) :
    mix n k (fun z => z^2) ≤ (2 * log 2 - 1)/2 := by
  have hn : 0 < n := by omega
  calc
    _ ≤ (∑ s ∈ range n, Grid.u (Grid.node n s)/2) / n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro s hs
      have ht : s < n := mem_range.mp hs
      rw [z_second hk h ht]
      exact (rescaled ht).2.1
    _ ≤ _ := by
      rw [← sum_div, div_right_comm]
      exact div_le_div_of_nonneg_right (Grid.u_avg hn) (by norm_num)

theorem mix_fourth {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k) (h : k < n) :
    mix n k (fun z => z^4) ≤ 3 * (3 - 4*log 2)/4 + 1/(8 * scaleSq n k) := by
  have hn' : 0 < n := by omega
  have hv := scaleSq_pos hk h
  calc
    _ ≤ (∑ s ∈ range n, (3 * (Grid.u (Grid.node n s))^2/4 +
        Grid.w (Grid.node n s)/2 / scaleSq n k)) / (n:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro s hs
      have ht : s < n := mem_range.mp hs
      refine (z_fourth hn hk h ht).trans (add_le_add ?_ ?_)
      · have hp := pow_le_pow_left₀ (rescaled ht).1 (rescaled ht).2.1 2
        linarith only [hp]
      · rw [mul_comm (scaleSq n k), ← div_div]
        exact div_le_div_of_nonneg_right (rescaled ht).2.2 hv.le
    _ = 3 * ((∑ s ∈ range n, (Grid.u (Grid.node n s))^2)/(n:ℝ))/4 +
          ((∑ s ∈ range n, Grid.w (Grid.node n s))/(n:ℝ))/2 / scaleSq n k := by
      rw [sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, ← mul_sum]
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Grid.square_avg hn') (by norm_num)) (by norm_num)
      · refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (Grid.w_avg hn') (by norm_num : (0:ℝ) ≤ 2)) hv.le).trans ?_
        exact le_of_eq (by field_simp; ring)

theorem high_range {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    4 ≤ n ∧ 0 < k ∧ k < n ∧ 2.34 ≤ scaleSq n k := by
  have hn : 0 < n := by omega
  have hk : (39:ℝ)*n ≤ 50*k := by exact_mod_cast hm
  have hr' : (k:ℝ)+3 ≤ n := by exact_mod_cast hr
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [scaleSq, le_div_iff₀ (by positivity)]
  nlinarith only [hk, mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) k)]

theorem mixture_bounds {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    mix n k (fun z => z^2) < 0.194 ∧ mix n k (fun z => z^4) < 0.225 := by
  obtain ⟨hn,hk,h,hv⟩ := high_range hm hr
  refine ⟨(mix_second hk h).trans_lt ?_, (mix_fourth hn hk h).trans_lt ?_⟩
  · linarith only [Real.log_two_lt_d9]
  · have hx : 1/(8 * scaleSq n k) ≤ 1/(8 * (2.34:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith only [hx, Real.log_two_gt_d9]

end SelectionUrn

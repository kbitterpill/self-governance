import CountCentral

/-!
# Cost of the factorial corrections, and the derivative ratio at k
-/
open Real
noncomputable section
namespace SelectionCounts

def cost0 (n k : ℕ) : ℝ :=
  (k:ℝ)/(12*(↑(n-k):ℝ)*n) + 1/(144*(n:ℝ)^2)

theorem cost0_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < cost0 n k := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  unfold cost0
  positivity

theorem corr_lower {n k : ℕ} (h : k < n) :
    -(cost0 n k) < corr n - corr (n-k) := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have he : (k:ℝ)/(12*(↑(n-k):ℝ)*n) =
      1/(12*(↑(n-k):ℝ))-1/(12*(n:ℝ)) := by
    field_simp
    rw [Nat.cast_sub h.le]
    ring
  have hb : 1/(12*(n:ℝ))-1/(144*(n:ℝ)^2) ≤ 1/(12*(n:ℝ)+1) := by
    field_simp
    nlinarith
  rw [cost0,he]
  linarith only [(robbins hn).1,(robbins hr).2,hb]

private theorem size_bound {k r : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    2*(k+2*r)^2 ≤ 9*k*r*(k+r) := by
  have hk0 : 0 < k := by linarith
  have hr0 : 0 < r := by linarith
  have ha : 0 ≤ 7*k+r-8 := by linarith
  have he : 9*k*r*(k+r)-2*(k+2*r)^2 =
      2*k^2*(r-1)+8*r^2*(k-1)+k*r*(7*k+r-8) := by ring
  rw [← sub_nonneg,he]
  have := sub_nonneg.mpr hk
  have := sub_nonneg.mpr hr
  positivity

theorem cost0_small {n k : ℕ} (hk : 0 < k) (h : k < n) :
    cost0 n k < frac n k ^ 2/2 := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hm := width_pos h
  have hb := size_bound (show (1:ℝ) ≤ k by exact_mod_cast hk)
    (show (1:ℝ) ≤ (↑(n-k):ℝ) by exact_mod_cast hr)
  rw [← width_eq h.le, ← Nat.cast_add, Nat.add_sub_of_le h.le] at hb
  have hc : (↑(n-k):ℝ) ≤ (k:ℝ)*n := by
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub h.le]
    nlinarith
  have hu : (1:ℝ)/(144*n^2) ≤ k/(144*(↑(n-k):ℝ)*n) := by
    field_simp
    simpa only [mul_comm] using hc
  calc
    cost0 n k ≤ k/(12*(↑(n-k):ℝ)*n) + k/(144*(↑(n-k):ℝ)*n) :=
      add_le_add le_rfl hu
    _ < k/(9*(↑(n-k):ℝ)*n) := by field_simp;norm_num
    _ ≤ frac n k^2/2 := by
      unfold frac
      field_simp
      linarith only [hb]

theorem H_central_lower {n k : ℕ} (hk : 0 < k) (h : k < n) :
    spread n k*exp (-cost0 n k) < H n k k := by
  rw [H_central hk h]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (corr_lower h)) (spread_pos hk h)

theorem R_central {n k : ℕ} (hk : 0 < k) (h : k < n) : 1 < R n k k := by
  have hm := width_pos h
  have hs := spread_pos hk h
  have hsq := spread_sq hk h
  have hl : spread n k < exp (-cost0 n k) := by
    linarith only [Real.add_one_le_exp (-cost0 n k),hsq,sq_nonneg (1-spread n k),
      cost0_small hk h]
  have he := (mul_lt_mul_of_pos_left hl hs).trans (H_central_lower hk h)
  rw [← pow_two,hsq,frac] at he
  have hk0 : 0 < (k:ℝ) := by positivity
  have hkw : (k:ℝ) < width n k := by linarith only [width_lt h]
  have hd := square_pos hk0 hkw
  unfold R
  field_simp at he ⊢
  linarith only [he]

end SelectionCounts

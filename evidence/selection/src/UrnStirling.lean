import UrnFlux
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Both central estimates from the Stirling sequence

The normalized Stirling sequence decreases to √π. Its values at
3 and 11 suffice for the lower estimate, with room to spare.
-/

open Real Stirling
noncomputable section
namespace SelectionUrn.Beta

def sigma (n k : ℕ) := √(scaleSq n k)

theorem sigma_pos {n k : ℕ} (hk : 0 < k) (h : k < n) :
    0 < sigma n k := Real.sqrt_pos_of_pos (scaleSq_pos hk h)

theorem sigma_sq {n k : ℕ} (h : k ≤ n) :
    sigma n k ^ 2 = scaleSq n k := Real.sq_sqrt (scaleSq_nonneg h)

private theorem stir_mono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) :
    stirlingSeq j ≤ stirlingSeq i := by
  have h' := stirlingSeq'_antitone (show i-1 ≤ j-1 by omega)
  simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi,
    Nat.sub_add_cancel (by omega : 1 ≤ j)] using h'

private theorem stir_form {j : ℕ} (hj : 0 < j) :
    stirlingSeq j = (j.factorial:ℝ) * (exp 1)^j / (√(2*j:ℝ)*(j:ℝ)^j) := by
  rw [stirlingSeq, div_pow]
  field_simp

private theorem stir_three : stirlingSeq 3 ≤ 1.824 := by
  rw [stir_form (by norm_num : 0 < 3)]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have hs : (2.449:ℝ) ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial] at he ⊢
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,hs]

private theorem stir_eleven : stirlingSeq 11 ≤ 1.787 := by
  rw [stir_form (by norm_num : 0 < 11)]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
  have hs : (4.690:ℝ) ≤ √22 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial] at he ⊢
  rw [div_le_iff₀ (by positivity)]
  linarith only [he,hs]

private theorem mass_center {n k : ℕ} (hk : 0 < k) (h : k < n) :
    mass n k ((k:ℝ)/n) =
      n.choose k * ((k:ℝ)^k * (↑(n-k):ℝ)^(n-k)) / (n:ℝ)^n := by
  have hn : 0 < n := by omega
  have he : (1:ℝ)-(k:ℝ)/n = (↑(n-k):ℝ)/n := by rw [Nat.cast_sub h.le]; field_simp
  have hs : (n:ℝ)^k * (n:ℝ)^(n-k) = (n:ℝ)^n := by rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [mass, he, div_pow, div_pow, ← hs]
  field_simp

private theorem sqrt_factor {n k : ℕ} (hk : 0 < k) (h : k < n) :
    √2 * sigma n k * √(2*n:ℝ) = √(2*k:ℝ)*√(2*(↑(n-k):ℝ)) := by
  have hn : 0 < n := by omega
  have hs := scaleSq_nonneg h.le
  unfold sigma
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), Nat.cast_sub h.le]
  congr 1
  unfold scaleSq
  field_simp

theorem scaled_mass {n k : ℕ} (hk : 0 < k) (h : k < n) :
    (sigma n k * mass n k ((k:ℝ)/n)) *
      (√2 * stirlingSeq k * stirlingSeq (n-k)) = stirlingSeq n := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hf : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h.le
  have hx : (exp 1)^k * (exp 1)^(n-k) = (exp 1)^n := by
    rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [mass_center hk h, stir_form hk, stir_form hr, stir_form hn]
  field_simp
  rw [← hf, ← hx]
  linear_combination (n.choose k:ℝ)*k.factorial*(n-k).factorial*
    (exp 1)^k*(exp 1)^(n-k) * sqrt_factor hk h

theorem scaled_mass_bounds {n k : ℕ} (hm : 39*n ≤ 50*k) (hr : k+3 ≤ n) :
    0.38 < sigma n k * mass n k ((k:ℝ)/n) ∧
      sigma n k * mass n k ((k:ℝ)/n) < 0.399 := by
  have hk : 0 < k := by omega
  have hn : 0 < n := by omega
  have hu : 0 < n-k := by omega
  have ha : (1.772:ℝ) ≤ √π :=
    (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by linarith [Real.pi_gt_d6])
  have hb : √2 ≤ (1.415:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc := sqrt_pi_le_stirlingSeq hk.ne'
  have hd := sqrt_pi_le_stirlingSeq hu.ne'
  have hp : 0 < stirlingSeq k := by linarith
  have hq : 0 < stirlingSeq (n-k) := by linarith
  have hv : 0 < √2 * stirlingSeq k * stirlingSeq (n-k) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ hv.le
    rw [scaled_mass hk (by omega)]
    have hl := (stir_mono (by norm_num : 0 < 11) (by omega : 11 ≤ k)).trans stir_eleven
    have hr' := (stir_mono (by norm_num : 0 < 3) (by omega : 3 ≤ n-k)).trans stir_three
    have he := mul_le_mul (mul_le_mul hb hl hp.le (by norm_num)) hr' hq.le (by norm_num)
    linarith only [he,ha,sqrt_pi_le_stirlingSeq hn.ne']
  · apply lt_of_mul_lt_mul_right _ hv.le
    rw [scaled_mass hk (by omega)]
    have hs : (2.5065:ℝ) ≤ √2 * √π := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_d6])
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    have hz := mul_le_mul_of_nonneg_right hs' hp.le
    linarith only [hz,hp,stir_mono hk (by omega : k ≤ n)]

end SelectionUrn.Beta

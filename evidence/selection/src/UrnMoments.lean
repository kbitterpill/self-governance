import UrnDifference

/-!
# Hypergeometric moments from the finite difference formula

Apply the identity to 1, x, x² and x³. No asymptotics enter.
-/

open Finset
noncomputable section
namespace SelectionUrn

theorem avg_add (N K s : ℕ) (f g : ℕ → ℝ) :
    avg N K s (fun j => f j + g j) = avg N K s f + avg N K s g := by
  simp only [avg, add_mul, sum_add_distrib]

theorem moment_one {N K s : ℕ} (hN : 0 < N) (hs : s ≤ N) :
    moment N K s 1 = 0 := by
  have h := recurrence (K := K) hN hs (fun _ => 1)
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp only [sub_self, mul_zero, mul_one, avg, zero_mul, sum_const_zero,
    mul_eq_zero, hn, false_or] at h
  simpa only [moment, avg, pow_one] using h

theorem count_mean {N K s : ℕ} (hN : 0 < N) (hK : K ≤ N) (hs : s ≤ N) :
    avg N K s (fun j => j) = center N K s := by
  have h := moment_one (K := K) hN hs
  simp only [moment, pow_one, avg_sub, avg_const hK hs] at h
  exact sub_eq_zero.mp h

theorem variance_id {N : ℕ} (hN : 1 < N) (K s : ℕ) :
    ((N:ℝ)-1) * variance N K s = constCoeff N K s := by
  have hn : (0:ℝ) < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  unfold variance
  field_simp

theorem moment_two {N K s : ℕ} (hN : 1 < N) (hK : K ≤ N) (hs : s ≤ N) :
    moment N K s 2 = variance N K s := by
  have h := recurrence (K := K) (by omega : 0 < N) hs (fun x => x)
  have hm := moment_one (K := K) (by omega : 0 < N) hs
  simp only [moment, pow_one] at hm
  simp only [add_sub_cancel_left, mul_one, avg_add, avg_sub, avg_mul, hm, avg_const hK hs,
    ← sq] at h
  have hn : (0:ℝ) < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  apply mul_left_cancel₀ hn.ne'
  rw [variance_id hN]
  unfold moment
  linarith only [h]

theorem moment_three {N K s : ℕ} (hN : 1 < N) (hK : K ≤ N) (hs : s ≤ N) :
    ((N:ℝ)-2) * moment N K s 3 =
      ((N:ℝ)-2*linCoeff N K s) * variance N K s := by
  let a := linCoeff N K s
  let b := constCoeff N K s
  have h := recurrence (K := K) (by omega : 0 < N) hs (fun x => x^2)
  have id (x : ℝ) :
      (x^2 - a*x + b) * ((x+1)^2-x^2) =
      2*x^3 + (1-2*a)*x^2 + (2*b-a)*x + b := by ring
  have hm := moment_one (K := K) (by omega : 0 < N) hs
  have hv := moment_two hN hK hs
  simp only [moment, pow_one] at hm hv
  dsimp only [a,b] at id
  simp only [id, show ∀ x : ℝ, x*x^2=x^3 from fun x => by ring,
    avg_add, avg_mul, hm, hv, avg_const hK hs] at h
  unfold moment
  linarith only [h, variance_id hN K s]

theorem moment_four {N K s : ℕ} (hN : 1 < N) (hK : K ≤ N) (hs : s ≤ N) :
    ((N:ℝ)-3) * moment N K s 4 =
      (3-3*linCoeff N K s) * moment N K s 3 +
      (3*constCoeff N K s-3*linCoeff N K s+N) * variance N K s := by
  let a := linCoeff N K s
  let b := constCoeff N K s
  have h := recurrence (K := K) (by omega : 0 < N) hs (fun x => x^3)
  have id (x : ℝ) :
      (x^2 - a*x + b) * ((x+1)^3-x^3) =
      3*x^4 + (3-3*a)*x^3 + (1-3*a+3*b)*x^2 + (3*b-a)*x + b := by ring
  have hm := moment_one (K := K) (by omega : 0 < N) hs
  have hv := moment_two hN hK hs
  simp only [moment, pow_one] at hm hv
  dsimp only [a,b] at id
  simp only [id, show ∀ x : ℝ, x*x^3=x^4 from fun x => by ring,
    avg_add, avg_mul, hm, hv, avg_const hK hs] at h
  unfold moment
  linarith only [h, variance_id hN K s]

end SelectionUrn

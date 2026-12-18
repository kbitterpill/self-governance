import StoppedCore
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integer beta integrals and their log moments

All intervals are bounded. The factor x log x is extended continuously
through zero, so the only differentiation involving log is in (0,1).
-/

open Real Set intervalIntegral
noncomputable section
namespace SelectionStop

def harmonic (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 1/((j:ℝ)+1)
def kernel (k r : ℕ) (x : ℝ) : ℝ := x^k*(1-x)^r
def normB (k r : ℕ) : ℝ :=
  (k.factorial:ℝ) * r.factorial / (k+r+1).factorial

theorem harmonic_succ (k : ℕ) : harmonic (k+1) = harmonic k + 1/((k:ℝ)+1) :=
  Finset.sum_range_succ _ _

theorem normB_pos (k r : ℕ) : 0 < normB k r := by
  have h1 := Nat.factorial_pos k
  have h2 := Nat.factorial_pos r
  have h3 := Nat.factorial_pos (k+r+1)
  unfold normB
  positivity

theorem normB_zero (k : ℕ) : normB k 0 = 1 / ((k:ℝ)+1) := by
  unfold normB
  have := Nat.factorial_pos k
  rw [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem normB_swap (k r : ℕ) : normB k r = normB r k := by
  unfold normB
  rw [mul_comm,Nat.add_comm k r]

theorem normB_left (k r : ℕ) :
    normB (k+1) r = normB k r * ((k:ℝ)+1)/((k:ℝ)+r+2) := by
  have := Nat.factorial_pos (k+r+1)
  unfold normB
  rw [Nat.factorial_succ k,show k+1+r+1=k+r+1+1 by omega,
    Nat.factorial_succ (k+r+1)]
  push_cast
  field_simp
  ring

theorem normB_step (k r : ℕ) :
    normB k (r+1) = normB k r - normB (k+1) r := by
  rw [normB_swap k (r+1), normB_left r k, normB_swap r k,normB_left k r]
  field_simp
  ring

theorem kernel_cont (k r : ℕ) : Continuous (kernel k r) := by unfold kernel; fun_prop

theorem kernel_log_cont {k : ℕ} (hk : 0 < k) (r : ℕ) :
    Continuous (fun x => kernel k r x * log x) := by
  have he : (fun x => kernel k r x * log x) =
      (fun x => kernel (k-1) r x * (x * log x)) := by
    funext x
    unfold kernel
    rw [show x^k=x^(k-1)*x by rw [← pow_succ,Nat.sub_add_cancel hk]]
    ring
  rw [he]
  exact (kernel_cont (k-1) r).mul Real.continuous_mul_log

private theorem kernel_step (k r : ℕ) :
    kernel k (r+1) = fun x => kernel k r x - kernel (k+1) r x := by
  funext x
  unfold kernel
  rw [pow_succ,pow_succ]
  ring

theorem kernel_integral (k r : ℕ) :
    (∫ x in (0:ℝ)..1, kernel k r x) = normB k r := by
  induction r generalizing k with
  | zero =>
    simp only [kernel,pow_zero,mul_one,integral_pow,normB_zero]
    simp
  | succ r ih =>
    rw [kernel_step, integral_sub ((kernel_cont k r).intervalIntegrable _ _)
      ((kernel_cont (k+1) r).intervalIntegrable _ _), normB_step]
    rw [ih, ih]

private theorem power_log {k : ℕ} (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, x^k * log x) = -1/((k:ℝ)+1)^2 := by
  let F := fun x : ℝ => (x^k * (x*log x) - x^(k+1)/((k:ℝ)+1))/((k:ℝ)+1)
  have hc : Continuous F := by
    have hm : Continuous (fun x : ℝ => x^k * (x*log x)) :=
      (continuous_id'.pow k).mul Real.continuous_mul_log
    exact (hm.sub ((continuous_id'.pow (k+1)).div_const _)).div_const _
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt F (x^k * log x) x := by
    have h := hasDerivAt_id' x
    have he := ((((h.fun_pow k).fun_mul (Real.hasDerivAt_mul_log hx.1.ne')).fun_sub
      ((h.fun_pow (k+1)).div_const ((k:ℝ)+1))).div_const ((k:ℝ)+1))
    convert he using 1 <;> try rfl
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have hp : x^(k-1)*x=x^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    field_simp
    linear_combination -(k:ℝ)*log x*hp
  have hi : Continuous (fun x : ℝ => x^k*log x) := by
    simpa only [kernel,pow_zero,mul_one] using kernel_log_cont hk 0
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
    (hi.intervalIntegrable _ _)]
  simp [F]
  field_simp

theorem kernel_log_integral {k : ℕ} (hk : 0 < k) (r : ℕ) :
    (∫ x in (0:ℝ)..1, kernel k r x * log x) =
      normB k r * (harmonic k - harmonic (k+r+1)) := by
  induction r generalizing k with
  | zero =>
    simp only [kernel,pow_zero,mul_one,power_log hk,normB_zero,Nat.add_zero,harmonic_succ]
    field_simp
    ring
  | succ r ih =>
    have he : (fun x => kernel k (r+1) x * log x) =
        fun x => kernel k r x * log x - kernel (k+1) r x * log x := by
      funext x
      rw [kernel_step,sub_mul]
    rw [he, integral_sub ((kernel_log_cont hk r).intervalIntegrable _ _)
       ((kernel_log_cont (by omega : 0 < k+1) r).intervalIntegrable _ _),
      ih hk, ih (by omega : 0 < k+1), normB_step, normB_left,
      show k+1+r+1=k+r+1+1 by omega, show k+(r+1)+1=k+r+1+1 by omega,
      harmonic_succ k, harmonic_succ (k+r+1)]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one,
        show (k:ℝ)+r+1+1=(k:ℝ)+r+2 by ring]
    field_simp
    ring

end SelectionStop

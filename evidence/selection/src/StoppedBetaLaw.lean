import StoppedBetaIntegral

/-!
# Expectations under Beta(k,r)

Here r is the number of excess trials, not a shape shifted by one.
The normalization, first moments and log terms follow from the two
integer integrals. Both shapes are positive.
-/

open Real intervalIntegral
noncomputable section
namespace SelectionStop

def betaDensity (k r : ℕ) (x : ℝ) := kernel (k-1) (r-1) x / normB (k-1) (r-1)
def betaAvg (k r : ℕ) (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x * betaDensity k r x

theorem betaDensity_cont (k r : ℕ) : Continuous (betaDensity k r) :=
  (kernel_cont (k-1) (r-1)).div_const _

theorem betaDensity_nonneg (k r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ betaDensity k r x :=
  div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (normB_pos _ _).le

theorem beta_const (k r : ℕ) (c : ℝ) : betaAvg k r (fun _ => c) = c := by
  rw [betaAvg,integral_const_mul]
  unfold betaDensity
  rw [integral_div,kernel_integral,div_self (normB_pos _ _).ne',mul_one]

theorem beta_add (k r : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    betaAvg k r (fun x => f x+g x) = betaAvg k r f + betaAvg k r g := by
  have hf' : Continuous (fun x => f x * betaDensity k r x) :=
    hf.mul (betaDensity_cont _ _)
  have hg' : Continuous (fun x => g x * betaDensity k r x) :=
    hg.mul (betaDensity_cont _ _)
  simp only [betaAvg,add_mul,integral_add (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]

theorem beta_sub (k r : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    betaAvg k r (fun x => f x-g x) = betaAvg k r f - betaAvg k r g := by
  have hf' : Continuous (fun x => f x * betaDensity k r x) :=
    hf.mul (betaDensity_cont _ _)
  have hg' : Continuous (fun x => g x * betaDensity k r x) :=
    hg.mul (betaDensity_cont _ _)
  simp only [betaAvg,sub_mul,integral_sub (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]

theorem beta_mul (k r : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    betaAvg k r (fun x => c * f x) = c * betaAvg k r f := by
  simp only [betaAvg,mul_assoc,integral_const_mul]

theorem beta_swap (k r : ℕ) (f : ℝ → ℝ) :
    betaAvg k r (fun x => f (1-x)) = betaAvg r k f := by
  have h := integral_comp_sub_left (a := 0) (b := 1)
    (fun x => f x * betaDensity r k x) 1
  rw [sub_self,sub_zero] at h
  rw [betaAvg,betaAvg, ← h]
  apply integral_congr
  intro x _
  dsimp only [betaDensity,kernel]
  rw [sub_sub_cancel,normB_swap,mul_comm ((1-x)^(r-1))]

private theorem weighted_density {k : ℕ} (hk : 0 < k) (r : ℕ) (x : ℝ) :
    x * betaDensity k r x = kernel k (r-1) x / normB (k-1) (r-1) := by
  unfold betaDensity kernel
  rw [show x^k=x^(k-1)*x by rw [← pow_succ,Nat.sub_add_cancel hk]]
  ring

private theorem norm_ratio {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    normB k (r-1) / normB (k-1) (r-1) = (k:ℝ)/(k+r:ℝ) := by
  have hh := normB_left (k-1) (r-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_sub hr,Nat.cast_one,
    sub_add_cancel,show (k:ℝ)-1+((r:ℝ)-1)+2=(k:ℝ)+r by ring] at hh
  have hp := normB_pos (k-1) (r-1)
  rw [hh]
  field_simp

theorem beta_mean {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    betaAvg k r (fun x => x) = (k:ℝ)/(k+r:ℝ) := by
  unfold betaAvg
  simp only [weighted_density hk,integral_div,kernel_integral,norm_ratio hk hr]

theorem beta_log {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    betaAvg k r (fun x => x*log x) =
      (k:ℝ)/(k+r:ℝ)*(harmonic k-harmonic (k+r)) := by
  have he (x : ℝ) : x*log x*betaDensity k r x =
      kernel k (r-1) x * log x / normB (k-1) (r-1) := by
    rw [mul_right_comm,weighted_density hk]
    ring
  unfold betaAvg
  simp only [he,integral_div,kernel_log_integral hk,show k+(r-1)+1=k+r by omega]
  rw [← norm_ratio hk hr]
  ring

end SelectionStop

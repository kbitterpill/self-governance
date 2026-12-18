import UrnProcess

/-!
# A finite summation-by-parts formula for the hypergeometric law

No factorization or independence hypothesis is used for the moments.
-/

open Finset
noncomputable section
namespace SelectionUrn

def center (N K s : ℕ) : ℝ := (K:ℝ)*s/N

def moment (N K s q : ℕ) : ℝ :=
  avg N K s (fun j => ((j:ℝ) - center N K s)^q)

/-- Coefficients of (K-j)(s-j) as a quadratic in j - center. -/
def linCoeff (N K s : ℕ) : ℝ := (K:ℝ)+s-2*center N K s

def constCoeff (N K s : ℕ) : ℝ := ((K:ℝ)-center N K s) * ((s:ℝ)-center N K s)

def variance (N K s : ℕ) : ℝ := constCoeff N K s / (N-1:ℝ)

theorem coeff_formula {N : ℕ} (h : 0 < N) (K s : ℕ) :
    constCoeff N K s = ((K:ℝ)*(N-K:ℝ)) * ((s:ℝ)*(N-s:ℝ)) / (N:ℝ)^2 := by
  unfold constCoeff center
  field_simp

private def down (N K s j : ℕ) : ℝ := (j:ℝ) * (N-s-K+j:ℝ)
private def up (K s j : ℕ) : ℝ := ((K:ℝ)-j) * ((s:ℝ)-j)

/-- The two sides count exchanges of one mark and one unmarked ticket. -/
private theorem prefix_balance {N K s j : ℕ} (hs : s ≤ N) (hj : j < K) :
    down N K s (j+1) * prefixMass N K s (j+1) =
      up K s j * prefixMass N K s j := by
  have hf := step_choose (N-s) (K-(j+1))
  rw [show K-(j+1)+1=K-j by omega, Nat.cast_sub hs,
      Nat.cast_sub (show j+1 ≤ K by omega), Nat.cast_add, Nat.cast_one,
      show (K:ℝ)-(j+1:ℝ)+1=(K-j:ℝ) by ring,
      show (N:ℝ)-s-((K:ℝ)-(j+1:ℝ))=(N-s-K+((j:ℝ)+1):ℝ) by ring] at hf
  unfold down up prefixMass
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ = (((j:ℝ)+1)*s.choose (j+1)) *
        ((N-s-K+((j:ℝ)+1):ℝ) * (N-s).choose (K-(j+1))) / N.choose K := by ring
    _ = _ := by rw [step_choose, ← hf]; ring

private theorem shift {N K s : ℕ} (hs : s ≤ N) (f : ℕ → ℝ) :
    avg N K s (fun j => down N K s j * f j) =
    avg N K s (fun j => up K s j * f (j+1)) := by
  rw [avg, avg, sum_range_succ', sum_range_succ]
  have hz : down N K s 0 = 0 := by simp [down]
  have he : up K s K = 0 := by simp [up]
  simp only [hz, he, zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mul_right_comm, prefix_balance hs (mem_range.mp hj), mul_right_comm]

/-- Exact finite difference formula in the centered variable x=j-μ.
The boundary values vanish at j=0 and K, even if the support is smaller. -/
theorem recurrence {N K s : ℕ} (hN : 0 < N) (hs : s ≤ N) (f : ℝ → ℝ) :
    let x := fun j : ℕ => (j:ℝ)-center N K s
    let a := linCoeff N K s
    let b := constCoeff N K s
    N * avg N K s (fun j => x j * f (x j)) =
      avg N K s (fun j => ((x j)^2 - a * x j + b) * (f (x j+1)-f (x j))) := by
  intro x a b
  have h1 (j : ℕ) : down N K s j - up K s j = N * x j := by
    dsimp only [down, up, x, center]
    field_simp
    ring
  have h2 (j : ℕ) : up K s j = (x j)^2 - a * x j + b := by
    dsimp only [up, x, a, b, linCoeff, constCoeff]
    ring
  calc
    _ = avg N K s (fun j => down N K s j * f (x j)) -
        avg N K s (fun j => up K s j * f (x j)) := by
      rw [← avg_mul, ← avg_sub]
      congr 1
      funext j
      rw [← sub_mul, h1, mul_assoc]
    _ = _ := by
      rw [shift hs (fun j => f (x j)), ← avg_sub]
      congr 1
      funext j
      rw [h2, ← mul_sub, show x (j+1)=x j+1 by
        dsimp only [x]
        rw [Nat.cast_add, Nat.cast_one]
        ring]

end SelectionUrn

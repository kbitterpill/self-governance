import Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Future
namespace Model
variable (M : Model)

def R : ℝ := 1 / M.q
def a : ℝ := M.R * M.d
def A : ℝ := M.R * M.e
def b : ℝ := M.R * M.l
def D : ℝ := M.R * (M.e + M.g * (M.e - M.l))
def fn (n : ℝ) : ℝ := (1+M.g)*M.A^n - M.g*M.b^n
def Delay : Prop := ∃ C : ℝ, ∀ j : ℕ, (M.e + M.g * (M.e - M.l))^j *
    M.U.u (M.R^j) ≤ C

end Model

namespace Price

def Tail (W : ℝ → ℝ) (n : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 ≤ w → W w ≤ C + ε*w^(1-1/n)

def Priced (W : ℝ → ℝ) (p P : ℝ) : Prop :=
  IsLUB {v : ℝ | ∃ w : ℝ, 0 ≤ w ∧ v = W w - p*w} P

/-- The supremum can be approached on both sides of z, with strict inequality
on the low side. The value P at p is a global upper bound. The price t
certifies the comparison for the exponent n by a positive difference u. -/
structure Witness (W : ℝ → ℝ) (z n p P t u : ℝ) : Prop where
  pos : 0 < p
  priced : Priced W p P
  below : ∀ L : ℝ, (∀ w : ℝ, 0 ≤ w → w < z → W w - p*w ≤ L) → P ≤ L
  low : 0 < t
  order : t ≤ p
  surplus : p*z ≤ n*u
  peak : Priced W t (P+u)
  compare : ∀ s : ℝ, 0 < s → ∀ w : ℝ, 0 ≤ w → W w - s*w ≤ P+(t/s)^(n-1)*u

end Price
end Future

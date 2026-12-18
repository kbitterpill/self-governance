import StepDeviation

/-!
A sufficient certificate for an increasing stationary equilibrium.
One geometric block describes the rule everywhere. Values use c^d throughout.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market
variable (P : Market)

def score (V : ℝ → ℝ) (k y : ℝ) := (P.R*k-y)^P.d + P.η*V y

/-- A block's action at k in [1,x) is x * a(k/x). At w in [1/x,1]
the same policy compares the alternatives in [1,x) using a(w). -/
structure Block (x : ℝ) (a F : ℝ → ℝ) : Prop where
  gt : 1 < x
  lt : x < P.R
  start : a (1/x) = 1
  mem : ∀ w ∈ Icc (1/x) 1, a w ∈ Ico 1 x
  affordable : ∀ w ∈ Icc (1/x) 1, a w ≤ P.R*w
  recursion : ∀ k ∈ Ico 1 x,
    F k = (P.R*k-x*a (k/x))^P.d + P.δ*x^P.d*F (a (k/x))
  bounded : ∃ C : ℝ, ∀ k ∈ Ico 1 x, |F k| ≤ C
  best : ∀ w ∈ Icc (1/x) 1, ∀ y ∈ Ico 1 x, y ≤ P.R*w →
    P.score F w y ≤ P.score F w (a w)
  tie : P.score F 1 (a 1) = (P.R-x)^P.d + P.η*x^P.d*F 1

/-- The prescribed action and value after multiplying wealth by a grid power. -/
structure Grid (x : ℝ) (a F g W : ℝ → ℝ) : Prop where
  choose : ∀ n : ℤ, ∀ k ∈ Ico 1 x, g (x^n*k) = x^n*(x*a (k/x))
  value : ∀ n : ℤ, ∀ k ∈ Ico 1 x, W (x^n*k) = (x^n)^P.d*F k

/-- A first target followed by a possible linear portion of the rule. -/
def aim (x m w : ℝ) := max 1 ((m*P.R*w+x)/(P.R+m))
def pivot (x m : ℝ) := x*(m+P.R-x)/(m*P.R)
def cellV (x m k : ℝ) :=
  (P.R*k-x*P.aim x m (k/x))^P.d +
    P.δ*x^P.d*((P.R*P.aim x m (k/x)-x)^P.d+P.δ*x^P.d*P.growthValue x)

/-- Conditions at one growth factor. The bend comparison is needed only
when the increasing portion is nonempty. -/
structure Root (x m : ℝ) : Prop where
  gt : 1 < x
  lt : x < P.R
  mpos : 0 < m
  mlt : m < 1
  mpow : m^P.γ = P.η*P.R
  range : P.aim x m 1 ≤ P.pivot x m
  bend : P.pivot x m < x →
    P.η * (1 + P.δ*m^P.d) * (P.R^2/(P.R+m)) *
      (P.R*P.pivot x m-x)^(-P.γ) ≤ (P.R-P.pivot x m)^(-P.γ)
  balance : (P.R-P.aim x m 1)^P.d +
    P.η*((P.R*P.aim x m 1-x)^P.d+P.δ*x^P.d*P.growthValue x) =
      (P.R-x)^P.d + P.η*x^P.d*P.growthValue x

/-- Local accounting and values on the two parts of the block. -/
structure Shape (x m : ℝ) : Prop where
  start : P.aim x m (1/x) = 1
  mem : ∀ w ∈ Icc (1/x) 1, P.aim x m w ∈ Ico 1 x
  affordable : ∀ w ∈ Icc (1/x) 1, P.aim x m w < P.R*w
  range : ∀ w ∈ Icc (1/x) 1, P.aim x m w ≤ P.pivot x m
  base : P.cellV x m 1 = P.growthValue x
  flat : ∀ k ∈ Ico 1 x, k ≤ P.pivot x m →
    P.cellV x m k = (P.R*k-x)^P.d+P.δ*x^P.d*P.growthValue x
  bent : ∀ k ∈ Ico 1 x, P.pivot x m ≤ k →
    P.cellV x m k = (1+P.δ*m^P.d)*((P.R^2*k-x^2)/(P.R+m))^P.d +
      P.δ*x^P.d*(P.δ*x^P.d*P.growthValue x)
  bounded : ∃ C : ℝ, ∀ k ∈ Ico 1 x, |P.cellV x m k| ≤ C

end GlobalStrictSaving.Market


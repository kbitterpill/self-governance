import BoundarySaving

/-!
Objects used at the benchmark. A tail has a prescribed rule and ordinary
continuation at every wealth in its domain. The bound will identify that
continuation with the actual sum. Values are in positive power units.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

structure TailLaw (P : Market) (D : Set ℝ) (g V : ℝ → ℝ) : Prop where
  rise : ∀ k ∈ D, k < g k
  budget : ∀ k ∈ D, g k ≤ P.R*k
  recu : ∀ k ∈ D, V k = (P.R*k-g k)^P.d + P.δ*V (g k)
  optimal : ∀ k ∈ D, ∀ y ∈ D, y ≤ P.R*k → P.score V k y ≤ P.score V k (g k)
  bound : ∀ k ∈ D, 0 ≤ V k ∧ V k ≤ P.ceiling*k^P.d
  right : ∀ k ∈ D, Tendsto V (𝓝[>] k) (𝓝 (V k))

def startValue (P : Market) (x : ℝ) :=
  (P.B^P.d-(1-P.β)*(P.R-x)^P.d)/(P.β*(1-P.δ))

structure Steps (P : Market) (m : ℝ) (r x : ℕ → ℝ) : Prop where
  base : r 0 = 1
  gt : ∀ n, 1 < x n
  le : ∀ n, x n ≤ P.R-m*P.B
  next : ∀ n, r (n+1) = r n * x n
  reaches : ∀ k : ℝ, ∃ n, k < r n
  recu : ∀ n, P.startValue (x n) = (P.R-x n)^P.d + P.δ*(x n)^P.d*P.startValue (x (n+1))
  tie : ∀ n, (P.R-x n)^P.d + P.η*(x n)^P.d*P.startValue (x (n+1)) =
    P.B^P.d + P.η*P.startValue (x n)
  cap : ∀ n, 0 ≤ P.startValue (x n) ∧ P.startValue (x n) ≤ P.ceiling

def atFloor (P : Market) (b : ℝ) (hb : 0 ≤ b) : Market :=
  { P with a := b, floor_nonneg := hb }

end GlobalStrictSaving.Market

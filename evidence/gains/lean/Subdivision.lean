import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Certificates for the representation and the fairness frontier.
The first result abstracts a candidate price measure to its moments on
A^n*K.  Neither finiteness nor continuity of the set of candidates is
required.  The price-transport and limiting arguments are written proofs.
-/

noncomputable section
open Finset
namespace Subdivision

variable {ι : Type*}

/-- If two evaluations always have a common maximizer, agreement at
one moment implies agreement at the next one. We record a version with
an explicit error. -/
theorem next_estimate (a b c : ι → ℝ) (m N e C : ℝ) (hN : 0 < N)
    (diam : ∀ i j, a i-a j ≤ m)
    (bound : ∀ i j, c i-c j ≤ C)
    (joint : ∃ k, ∀ i, b i-N*a i ≤ b k-N*a k+e ∧
                         c i-N*b i ≤ c k-N*b k+e)
    (i j : ι) : b i-b j ≤ N*m+e+(C+e)/N := by
  obtain ⟨k,hk⟩ := joint
  have x : b i-b k ≤ N*m+e := by
    linarith only [(hk i).1,mul_le_mul_of_nonneg_left (diam i k) hN.le]
  have y : b k-b j ≤ (C+e)/N := by
    apply (le_div_iff₀ hN).mpr
    linarith only [(hk j).2,bound k j]
  linarith only [x,y]

/-- The common-support argument at a single curve. -/
theorem all_moments (M : ℕ → ι → ℝ)
    (base : ∀ i j, M 0 i = M 0 j)
    (bounded : ∀ n, ∃ B, 0 ≤ B ∧ ∀ i j, M n i - M n j ≤ B)
    (joint : ∀ n (N : ℝ), 0 < N → ∃ k, ∀ i,
       M (n+1) i-N*M n i ≤ M (n+1) k-N*M n k ∧
       M (n+2) i-N*M (n+1) i ≤ M (n+2) k-N*M (n+1) k) :
    ∀ n i j, M n i = M n j := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := bounded (n+2)
    have leall (i j : ι) : M (n+1) i ≤ M (n+1) j := by
      by_contra bad
      have gap : 0 < M (n+1) i-M (n+1) j := sub_pos.mpr (lt_of_not_ge bad)
      let N := (C+1)/(M (n+1) i-M (n+1) j)
      have np : 0 < N := by unfold N; positivity
      have hd : ∀ i j, M n i-M n j ≤ 0 := by
        intro a b
        exact sub_nonpos.mpr (ih a b).le
      have bound := next_estimate (M n) (M (n+1)) (M (n+2)) 0 N 0 C np hd hb
        (by simpa only [add_zero] using joint n N np) i j
      simp only [mul_zero,zero_add,add_zero] at bound
      have ne := ne_of_gt gap
      have eq : (M (n+1) i-M (n+1) j)*N=C+1 := by
        unfold N
        field_simp
      linarith only [eq, (le_div_iff₀ np).mp bound]
    intro i j
    exact le_antisymm (leall i j) (leall j i)

/-- Feasible movement of the denominator along a tangent at a cut. -/
lemma chart (M z : ℝ) (pos : 0<1+z*M) (hM : 0<M) :
    let R := 1+z*M
    (M/R^2)/(M/R) = 1/R ∧
    (2*M/R-z*M^2/R^2)/(M/R) = 1+1/R := by
  dsimp
  generalize er : 1+z*M=R
  have hp : 0<R := by linarith
  constructor <;> field_simp
  linarith

/-- The three-point obstruction in the binary example. -/
def polyKernel (u v : ℝ) := (12/13:ℝ)*(1+(u^2+u*v+v^2)/3)
def det3 (a b c d e f : ℝ) := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
theorem three_points :
    det3 (polyKernel (-1/4) (-1/4)) (polyKernel (-1/4) 0)
      (polyKernel (-1/4) (1/4)) (polyKernel 0 0)
      (polyKernel 0 (1/4)) (polyKernel (1/4) (1/4)) =
      -1/35152 := by norm_num [det3,polyKernel]

def h (d r : ℝ) := 1+(2*d-1)*r
def P (d r : ℝ) := (1+r)/h d r
def slope (d r : ℝ) := (1-d)/(r*(h d r)^2)
def Q (d x : ℝ) := (1-x)/(1-d^2*x)

lemma hpos {r d : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 < h d r := by unfold h; nlinarith

/-- A line in the second moment majorizes the favorable gain.
It also gives the tangent-to-endpoint certificate for small d. -/
theorem easy_tangent (d r t : ℝ) (hd : 0<d) (hd1 : d<1)
    (hr : 0 ≤ r) (hr1 : r<1) (ht : 0<t) (ht1 : t<1)
    (range : 1+(2*d-1)*(2*t+r) ≥ 0) :
    P d r ≤ P d t + slope d t * (r^2-t^2) := by
  have h1 := hpos hd hr hr1
  have h2 := hpos hd ht.le ht1
  have cert : P d t + slope d t * (r^2-t^2) - P d r =
      (1-d)*(r-t)^2*(1+(2*d-1)*(2*t+r))/(t*(h d t)^2*h d r) := by
    unfold P slope
    field_simp
    unfold h
    ring
  apply sub_nonneg.mp
  rw [cert]
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1.le) (sq_nonneg _))
    range) (by positivity)

theorem ordinary_range (d r t : ℝ) (hd : 1/3≤d)
    (hr : 0 ≤ r) (hr1 : r<1) (ht : 0<t) (ht1 : t<1) :
    1+(2*d-1)*(2*t+r) ≥ 0 := by
  nlinarith [mul_nonneg (show 0≤d-1/3 by linarith) (show 0≤2*t+r by linarith)]

theorem end_range (d r : ℝ) (hd : 0<d) (hd1 : d<1/3)
    (hr1 : r<1) :
    1+(2*d-1)*(2*(d/(1-2*d))+r) ≥ 0 := by
  have hp : 0<1-2*d := by linarith
  have e : 1+(2*d-1)*(2*(d/(1-2*d))+r)=(1-2*d)*(1-r) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg hp.le (sub_nonneg.mpr hr1.le)

theorem hard_tangent (d x y : ℝ) (hd : 0≤d) (hd1 : d<1)
    (hx : x≤1) (hy : y≤1) :
    Q d x ≤ Q d y - (1-d^2)/(1-d^2*y)^2*(x-y) := by
  have hx' : 0<1-d^2*x := by
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hx)]
  have hy' : 0<1-d^2*y := by
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hy)]
  have cert : Q d y - (1-d^2)/(1-d^2*y)^2*(x-y) - Q d x =
      d^2*(1-d^2)*(x-y)^2/((1-d^2*y)^2*(1-d^2*x)) := by
    unfold Q
    generalize ex : 1-d^2*x=X
    generalize ey : 1-d^2*y=Y
    have xp : 0<X := by linarith
    have yp : 0<Y := by linarith
    field_simp
    rw [← ex,← ey]
    ring
  apply sub_nonneg.mp
  rw [cert]
  have h1 : 0<1-d^2 := by nlinarith
  positivity

/-- A finite lottery cannot improve the adverse total at its own
second moment. -/
theorem worst_lottery [Fintype ι] (w r : ι → ℝ) (d : ℝ)
    (hd : 0≤d) (hd1 : d<1)
    (hw : ∀ i, 0≤w i) (unit : ∑ i, w i=1) (hr : ∀ i, (r i)^2≤1) :
    (∑ i, w i * Q d ((r i)^2)) ≤ Q d (∑ i, w i*(r i)^2) := by
  let y := ∑ i, w i*(r i)^2
  have hy : y≤1 := by
    calc
      y ≤ ∑ i, w i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hw i)
      _ = 1 := by simpa using unit
  let k := (1-d^2)/(1-d^2*y)^2
  have hsum : (∑ i, w i * Q d ((r i)^2)) ≤
      ∑ i, (w i * Q d y - k*(w i*(r i)^2-w i*y)) := by
    apply sum_le_sum
    intro i _
    have a := mul_le_mul_of_nonneg_left (hard_tangent d ((r i)^2) y hd hd1 (hr i) hy) (hw i)
    dsimp [k]
    linarith only [a]
  rw [sum_sub_distrib,← sum_mul,unit,← mul_sum,sum_sub_distrib,← sum_mul,unit] at hsum
  change _ ≤ Q d y
  change _ ≤ 1 * Q d y - k*(y-1*y) at hsum
  simpa using hsum

/-- For d at least one third, the favorable gain for the fixed radius t
is at least the mean for any finite lottery with second moment at most t². -/
theorem favorable_lottery [Fintype ι] (w r : ι → ℝ) (d t : ℝ)
    (hd : 1/3≤d) (hd1 : d<1) (ht : 0<t) (ht1 : t<1)
    (hw : ∀ i, 0≤w i) (unit : ∑ i, w i=1)
    (hr0 : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (moment : ∑ i, w i*(r i)^2≤t^2) :
    (∑ i, w i * P d (r i)) ≤ P d t := by
  have dp : 0<d := by linarith
  have slopePos : 0 ≤ slope d t := by
    have pos := hpos dp ht.le ht1
    have hd' := sub_pos.mpr hd1
    unfold slope
    positivity
  have s : (∑ i, w i*P d (r i)) ≤
      ∑ i, (w i*P d t+slope d t*(w i*(r i)^2-w i*t^2)) := by
    apply sum_le_sum
    intro i _
    have a := easy_tangent d (r i) t dp hd1 (hr0 i) (hr1 i) ht ht1
      (ordinary_range d (r i) t hd (hr0 i) (hr1 i) ht ht1)
    linarith only [mul_le_mul_of_nonneg_left a (hw i)]
  rw [sum_add_distrib,← sum_mul,unit,← mul_sum,sum_sub_distrib,← sum_mul,unit,
      one_mul,one_mul] at s
  exact s.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos slopePos (sub_nonpos.mpr moment)))

end Subdivision

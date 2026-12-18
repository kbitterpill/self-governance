import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Robustness to changing the other person's report. Values are
unnormalized in the lemmas, so subtracting a constant half cancels.
The finite convex combination may range over any lottery of permutations.
The construction of a marginal matching is separate. -/
open Finset
noncomputable section
namespace LabelComparison
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

def val (a x : ι → ℝ) := ∑ i, a i*x i
def Legal (x : ι → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def err (a b : ι → ℝ) := ∑ i, |a i-b i|

lemma payoff_diff (a b x y : ι → ℝ)
    (hx : Legal x) (hy : Legal y) :
    val a x - val a y ≤ val b x - val b y + err a b := by
  unfold val err
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h1 := hx i
  have h2 := hy i
  rcases le_total (a i) (b i) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1+x i-y i by linarith)]
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1-x i+y i by linarith)]

lemma tilt (p q B x y : ι → ℝ) (t ε : ℝ)
    (ht : 0 < t) (hx : Legal x) (hy : Legal y)
    (icB : val B x ≤ val B y + ε)
    (icOut : val (fun i => (1+t)*q i-t*p i) y ≤
             val (fun i => (1+t)*q i-t*p i) x + ε) :
    val p x ≤ val p y + (1+1/t)*err q B + (1+2/t)*ε := by
  have hc := payoff_diff q B x y hx hy
  have lin (z : ι → ℝ) :
      val (fun i => (1+t)*q i-t*p i) z = (1+t)*val q z-t*val p z := by
    unfold val
    simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [lin,lin] at icOut
  apply le_of_mul_le_mul_left _ ht
  have w : t*(1+1/t)=1+t := by field_simp; ring
  have w' : t*(1+2/t)=2+t := by field_simp; ring
  rw [mul_add,mul_add,← mul_assoc t (1+1/t),w,← mul_assoc t (1+2/t),w']
  linarith only [icOut, mul_le_mul_of_nonneg_left
    (show val q x - val q y ≤ ε+err q B by linarith [hc,icB])
    (show 0 ≤ 1+t by positivity)]

def mean (w : ω → ℝ) (p : ω → ι → ℝ) (i : ι) := ∑ j, w j * p j i

/-- A,B and Z are the target types and allocation. At each relabeling
p,q the source allocation at (p, (1+t)q-tp) is Y and the allocation at
(p,B) is X. L is the common relabeled first-person value at Y. -/
theorem transfer (A B Z : ι → ℝ) (w : ω → ℝ)
    (p q X Y : ω → ι → ℝ) (L t ε : ℝ) (ht : 0 < t)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j = 1)
    (hZ : Legal Z) (hx : ∀ j, Legal (X j)) (hy : ∀ j, Legal (Y j))
    (same : ∀ j, val (p j) (Y j) = L)
    (icA : ∀ j, val (p j) Z ≤ val (p j) (X j) + ε)
    (icB : ∀ j, val B (X j) ≤ val B (Y j) + ε)
    (icOut : ∀ j,
      val (fun i => (1+t)*q j i-t*p j i) (Y j) ≤
      val (fun i => (1+t)*q j i-t*p j i) (X j) + ε) :
    val A Z ≤ L + err A (mean w p) +
             (1+1/t)*(∑ j, w j * err (q j) B) + (2+2/t)*ε := by
  have old : ∀ j, w j * val (p j) Z ≤ w j*(L+(2+2/t)*ε)+(1+1/t)*(w j*err (q j) B) := by
    intro j
    have h := tilt (p j) (q j) B (X j) (Y j) t ε ht (hx j) (hy j) (icB j) (icOut j)
    rw [same j] at h
    rw [mul_left_comm (1+1/t), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [icA j]) (hw j)
  have comb := sum_le_sum (s := univ) (fun j _ => old j)
  rw [sum_add_distrib,← sum_mul,unit,one_mul,← mul_sum] at comb
  have hv : val (mean w p) Z = ∑ j, w j * val (p j) Z := by
    unfold val mean
    simp only [sum_mul,mul_assoc,mul_sum]
    rw [sum_comm]
  have diff := payoff_diff A (mean w p) Z (fun _ => 0) hZ (by intro i; norm_num)
  have zero (a : ι → ℝ) : val a (fun _ => 0) = 0 := by simp [val]
  rw [zero,zero,hv] at diff
  linarith

/-- The auxiliary redistribution sends the old pair to the target
exactly while the further second report is unchanged. -/
theorem affine (a b r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let p := a+r*(a-b)
    let c := b-s*(a-b)
    let t := r*s/(1+r+s)
    let q := (b+t*p)/(1+t)
    let g := (1+t)/(1+r)
    0 < t ∧ 0 < g ∧ g < 1 ∧
      g*p+(1-g)*c = a ∧ g*q+(1-g)*c = b ∧ (1+t)*q-t*p=b := by
  intro p c t q g
  have ht : 0 < t := by unfold t; positivity
  have hl : t < r := by unfold t; apply (div_lt_iff₀ (by positivity)).mpr; nlinarith
  have key : t*(1+r+s) = r*s := div_mul_cancel₀ _ (show 1+r+s ≠ 0 by positivity)
  refine ⟨ht,by unfold g; positivity,?_,?_,?_,?_⟩
  · unfold g
    apply (div_lt_one (by positivity)).mpr
    linarith
  · unfold g p c
    field_simp
    linarith only [congrArg (fun z : ℝ => (a-b)*z) key]
  · unfold g q p c
    field_simp
    linarith only [congrArg (fun z : ℝ => (a-b)*z) key]
  · unfold q
    field_simp
    ring

#print axioms LabelComparison.transfer
#print axioms LabelComparison.affine
end LabelComparison

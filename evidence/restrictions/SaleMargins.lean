import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Algebra for Sections 2 and 3 of When can buying a restriction hurt?
Behavioral premises are explicit. In particular the pointwise response
bound concerns total costly choice probability, conditional on taste.
-/
noncomputable section
namespace SaleMargins

/-- If one comparison has the higher load score by more than two tolerance
units, probability of costly choice in the harder comparison is at most
the easier probability plus one conditional lapse allowance. -/
theorem buffer {lo hi x y : ℝ}
    (diff : lo+2 < hi) (x1 : x ≤ 1) (y0 : 0 ≤ y)
    (drop : lo < -1 → x ≤ 0.05) (take : 1 < hi → 0.95 ≤ y) :
    x ≤ y+0.05 := by
  rcases lt_or_ge lo (-1) with h|h
  · linarith only [drop h,y0]
  · linarith only [take (by linarith only [diff,h]),x1]

/-- In the full menu the two zero-cost scores are 0 and -250w.
The two costly scores are 150w-100 and -300w-100. -/
theorem full_score (w : ℝ) :
    max (150*w-100) (-300*w-100) - max 0 (-250*w) =
      max (150*w) (-50*w) - 100 := by
  rcases le_total w 0 with h|h
  · rw [max_eq_right (by linarith : 150*w-100 ≤ -300*w-100),
        max_eq_right (by linarith : 0 ≤ -250*w),
        max_eq_right (by linarith : 150*w ≤ -50*w)]
    ring
  · rw [max_eq_left (by linarith : -300*w-100 ≤ 150*w-100),
        max_eq_left (by linarith : -250*w ≤ 0),
        max_eq_left (by linarith : -50*w ≤ 150*w)]
    ring

theorem pooled {w p a b : ℝ} (p1 : p ≤ 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (main : max (150*w) (-50*w) - 100 < -1 → p ≤ 0.05)
    (first : 1 < 150*w-95 → 0.95 ≤ a)
    (second : 1 < -50*w-95 → 0.95 ≤ b) :
    p ≤ a+b+0.05 := by
  rcases le_total (150*w) (-50*w) with h|h
  · rw [max_eq_right h] at main
    have q := buffer (lo:=-50*w-100) (hi:=-50*w-95) (by linarith) p1 b0 main second
    linarith
  · rw [max_eq_left h] at main
    have q := buffer (lo:=150*w-100) (hi:=150*w-95) (by linarith) p1 a0 main first
    linarith

theorem forecast {a b M N : ℝ} (buy : 38-1 ≤ 105*a)
    (refuse : 95*b ≤ 8+1) (high : a ≤ M+0.05) (low : N ≤ b+0.05) :
    15.76 < 100*(M-N) ∧ 1 < 100*(M-N)-8 := by
  constructor <;> linarith

theorem actual {a b c M N : ℝ} (work : 0.6 ≤ b) (pool : (a+c)/2 ≤ 0.25)
    (p : M ≤ a+c+0.05) (r : b ≤ N+0.05) :
    100*(M-N)-8 ≤ -8 := by linarith

/-- A single nonnegative projected pair is feasible at error m exactly
when (F-A)/2 ≤ m. This is the t=1/2 endpoint calculation. -/
theorem single_record {F A m : ℝ} (m0 : 0 ≤ m) (f : 0 ≤ F) (a : 0 ≤ A) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ |F - t*(F+A)| ≤ m) ↔ (F-A)/2 ≤ m := by
  constructor
  · rintro ⟨t,_,top,z⟩
    linarith only [(abs_le.mp z).2,mul_le_mul_of_nonneg_right top (add_nonneg f a)]
  intro h
  rcases le_or_gt A F with le|lt
  · refine ⟨1/2,by norm_num,le_rfl,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  have pos : 0 < F+A := by linarith
  refine ⟨F/(F+A),div_nonneg f pos.le,(div_le_iff₀ pos).mpr (by linarith),?_⟩
  rw [div_mul_cancel₀ _ pos.ne', sub_self,abs_zero]
  exact m0

theorem ordered_endpoints {F A G B m : ℝ} (s : 0 < F+A) (t : 0 < G+B) :
    (F-m)/(F+A) ≤ (G+m)/(G+B) ↔ (F*B-G*A)/(F+A+G+B) ≤ m := by
  rw [div_le_div_iff₀ s t, div_le_iff₀ (show 0 < F+A+G+B by linarith)]
  constructor <;> intro h <;> linarith only [h]

theorem mixture {F A G B : ℝ} (s : 0 < F+A) (t : 0 < G+B) :
    let r := (G+B)/(F+A+G+B)
    let m := (F*B-G*A)/(F+A+G+B)
    0 < r ∧ r < 1 ∧ r*F - (1-r)*G = m ∧ r*A - (1-r)*B = -m := by
  have top : 0 < F+A+G+B := by linarith
  dsimp
  refine ⟨div_pos t top,(div_lt_one top).mpr (by linarith),?_,?_⟩ <;> field_simp <;> ring

theorem both_margins {F A p m q : ℝ}
    (a : m ≤ F-p) (b : m ≤ p-A) (p0 : 0 ≤ p)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (1+q)*m ≤ F-q*A := by
  linarith only [a,mul_le_mul_of_nonneg_left b q0,
      mul_nonneg (sub_nonneg.mpr q1) p0]

theorem upper_bound {F G A B p m q D c : ℝ}
    (neg : 0 ≤ c) (p0 : 0 ≤ p)
    (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (one : |F-q*A| ≤ (1+q)*D) (two : |G-q*B| ≤ (1+q)*D)
    (wants : m ≤ F-G-c-p) (loses : m ≤ p-(A-B-c)) :
    m ≤ 2*D := by
  have s := both_margins wants loses p0 q0 q1
  apply le_of_mul_le_mul_left _ (show 0 < 1+q by linarith)
  linarith only [s,(abs_le.mp one).2,(abs_le.mp two).1,
      mul_nonneg (sub_nonneg.mpr q1) neg]

theorem load_bound {a b m k l : ℝ}
    (p : m ≤ (3*a-b)/4) (q : m ≤ (a+b)/8)
    (hi : k ≤ 1) (gap : a ≤ (k-l)/4)
    (total : a+b ≤ 1/2+(l+1)/4) : m ≤ 1/11 := by linarith

#print axioms buffer
#print axioms full_score
#print axioms pooled
#print axioms forecast
#print axioms actual
#print axioms single_record
#print axioms ordered_endpoints
#print axioms mixture
#print axioms both_margins
#print axioms upper_bound
#print axioms load_bound
end SaleMargins

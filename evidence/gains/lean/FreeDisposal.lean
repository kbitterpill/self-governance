import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A discrete dual proof of the cutoff lemma with disposal.
C j is the comparison at the cutoff of length j. A layer argument is
not needed here. We first put a decreasing antisymmetric sequence below
the cutoff values, then use the slack on each pair of opposite items.
The multiplicity construction for the common opponent is in the note.
-/
noncomputable section
open Finset
namespace FreeDisposal

def score (n : ℕ) (X C : ℕ → ℝ) :=
  C 0 + ∑ i ∈ range n, X i*(C (i+1)-C i)

lemma monotone_score (n : ℕ) (X C D : ℕ → ℝ)
    (unit : X 0 ≤ 1)
    (mono : ∀ i < n, X (i+1) ≤ X i)
    (pos : 0 ≤ X n)
    (major : ∀ i ≤ n, D i ≤ C i) :
    score n X D ≤ score n X C := by
  have aux (k : ℕ) (hk : k ≤ n) :
      X k*(C k-D k) ≤ score k X C - score k X D := by
    induction k with
    | zero =>
      simp only [score,range_zero,sum_empty,add_zero]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (major 0 (by omega))) unit
    | succ k ih =>
      have b := ih (by omega)
      have a := mul_le_mul_of_nonneg_right (mono k hk)
        (sub_nonneg.mpr (major (k+1) hk))
      unfold score at *
      rw [sum_range_succ,sum_range_succ]
      linarith only [a,b]
  exact sub_nonneg.mp ((mul_nonneg pos (sub_nonneg.mpr (major n le_rfl))).trans
    (aux n le_rfl))

lemma odd_score (n : ℕ) (X D : ℕ → ℝ)
    (mirror : ∀ i < n, X i + X (n-1-i) ≤ 1)
    (mono : ∀ i < n, D (i+1) ≤ D i)
    (odd : ∀ i ≤ n, D (n-i) = -D i) :
    0 ≤ score n X D := by
  let f (i : ℕ) := X i*(D (i+1)-D i)
  have pair : (∑ i ∈ range n, (D (i+1)-D i)) ≤
      ∑ i ∈ range n, (f i+f (n-1-i)) := by
    apply sum_le_sum
    intro i hi
    have hn := mem_range.mp hi
    have a : n-1-i+1=n-i := by omega
    have b : n-1-i=n-(i+1) := by omega
    have c := mul_le_mul_of_nonpos_right (mirror i hn) (sub_nonpos.mpr (mono i hn))
    dsimp only [f]
    rw [a, odd i (by omega), show D (n-1-i) = - D (i+1) from b ▸ odd (i+1) hn]
    linarith only [c]
  have z := odd 0 (by omega)
  rw [Nat.sub_zero] at z
  rw [sum_range_sub,sum_add_distrib,sum_range_reflect,z] at pair
  change 0 ≤ D 0 + ∑ i ∈ range n, f i
  linarith only [pair]

/-- The only constraints on X are weak ordering, a harmless zero
extension (index 2m), bounds at the ends, and mirrored feasibility.
C is the residual comparison for deterministic cutoffs. -/
theorem all_schedules (m : ℕ) (X C : ℕ → ℝ)
    (unit : X 0 ≤ 1)
    (ordered : ∀ i < 2*m, X (i+1) ≤ X i)
    (pos : 0 ≤ X (2*m))
    (mirror : ∀ i < 2*m, X i + X (2*m-1-i) ≤ 1)
    (early : ∀ i ≤ m, 0 ≤ C i)
    (late : ∀ i j, m ≤ i → i ≤ j → j ≤ 2*m → C j ≤ C i)
    (opposite : ∀ i ≤ m, 0 ≤ C i+C (2*m-i)) :
    0 ≤ score (2*m) X C := by
  let D (i : ℕ) := if i≤m then -min 0 (C (2*m-i)) else min 0 (C i)
  have major (i : ℕ) (hi : i ≤ 2*m) : D i ≤ C i := by
    dsimp only [D]
    split_ifs with t
    · rw [neg_le]
      exact le_min (by linarith [early i t]) (by linarith [opposite i t])
    · exact min_le_right _ _
  have odd (i : ℕ) (hi : i ≤ 2*m) : D (2*m-i) = -D i := by
    dsimp only [D]
    rw [Nat.sub_sub_self hi]
    rcases lt_trichotomy i m with h|h|h
    · rw [if_neg (show ¬2*m-i≤m by omega),if_pos h.le,neg_neg]
    · subst i
      rw [show 2*m-m=m by omega,min_eq_left (early m le_rfl)]
      simp
    · rw [if_pos (show 2*m-i≤m by omega),if_neg (not_le.mpr h)]
  have mono (i : ℕ) (hi : i < 2*m) : D (i+1) ≤ D i := by
    dsimp only [D]
    by_cases h : i<m
    · rw [if_pos (show i+1≤m by omega),if_pos h.le]
      exact neg_le_neg (min_le_min_left 0 (late _ _ (by omega) (by omega) (by omega)))
    · rw [if_neg (show ¬i+1≤m by omega)]
      by_cases k : i≤m
      · rw [if_pos k]
        exact le_trans (min_le_left _ _) (neg_nonneg.mpr (min_le_left _ _))
      · rw [if_neg k]
        exact min_le_min_left 0 (late _ _ (by omega) (by omega) (by omega))
  exact (odd_score _ _ _ mirror mono odd).trans (monotone_score _ _ _ _ unit ordered pos major)

/-- Two successive positive densities are chosen so the old gap A
and the new gap B obey A-B=2cAB+e. -/
theorem comparison (A B v c e : ℝ)
    (hA : 0≤A) (hB : 0≤B)
    (hl : v*B<1) (hv : 0<v) (h1 : v≤1) (hc : c≤v)
    (he : 0≤e) (shape : A-B ≤ 2*c*A*B+e) :
    2-e ≤ 1/(1-v*B)+1/(1+v*A) := by
  have l : 0<1-v*B := by linarith
  have r : 0<1+v*A := by positivity
  have step : v*(A-B)-2*v^2*A*B ≤ e := by
    nlinarith only [mul_le_mul_of_nonneg_left shape hv.le,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ v*A*B by positivity),
      mul_le_of_le_one_left he h1]
  apply le_of_mul_le_mul_right _ (mul_pos l r)
  have cert : (1/(1-v*B)+1/(1+v*A))*((1-v*B)*(1+v*A)) =
      1+v*A+(1-v*B) := by field_simp
  rw [cert]
  by_cases ok : v*(A-B)-2*v^2*A*B ≤ 0
  · nlinarith only [ok, mul_nonneg he (mul_pos l r).le]
  · have k : 1 ≤ (1-v*B)*(1+v*A) := by
      nlinarith [show 0 ≤ v^2*A*B by positivity]
    nlinarith only [step,mul_le_mul_of_nonneg_left k he]

/-- The paired-cut multiplier. -/
theorem mirror_gain (t h F u g l e : ℝ)
    (ht : 0<t) (hh : 0≤h) (hF : 0≤F)
    (test : 2-e ≤ 1/g+1/l) :
    (u+t*F+2*h*F/g-1/2)-(1+(2-e)*h/t)*(u+t*F-1/2) +
    ((1-u+t*F+2*h*F/l-1/2)-(1+(2-e)*h/t)*(1-u+t*F-1/2)) ≥ 0 := by
  have H := mul_le_mul_of_nonneg_left test (show 0 ≤ 2*h*F by positivity)
  apply le_of_mul_le_mul_left _ ht
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left H ht.le,
    congrArg (fun y : ℝ => t*(2-e)*h*F*y) (mul_inv_cancel₀ (ne_of_gt ht))]


def gain (n : ℕ) (X P : ℕ → ℝ) :=
  (∑ i ∈ range n, X i*(P (i+1)-P i))-1/2

def diff (L : ℝ) (P Q : ℕ → ℝ) (j : ℕ) :=
  Q j-1/2-L*(P j-1/2)

theorem comparison_all (m : ℕ) (X P Q : ℕ → ℝ) (L : ℝ)
    (p0 : P 0=0) (q0 : Q 0=0)
    (unit : X 0 ≤ 1)
    (ordered : ∀ i < 2*m, X (i+1) ≤ X i)
    (pos : 0 ≤ X (2*m))
    (mirror : ∀ i < 2*m, X i + X (2*m-1-i) ≤ 1)
    (early : ∀ i ≤ m, 0 ≤ diff L P Q i)
    (late : ∀ i j, m ≤ i → i ≤ j → j ≤ 2*m → diff L P Q j ≤ diff L P Q i)
    (opposite : ∀ i ≤ m, 0 ≤ diff L P Q i+diff L P Q (2*m-i)) :
    L*gain (2*m) X P ≤ gain (2*m) X Q := by
  have h := all_schedules m X (diff L P Q) unit ordered pos mirror early late opposite
  have e : score (2*m) X (diff L P Q) = gain (2*m) X Q - L*gain (2*m) X P := by
    unfold score gain
    have aux : (∑ i ∈ range (2*m), X i*(diff L P Q (i+1)-diff L P Q i)) =
        ∑ i ∈ range (2*m), (X i*(Q (i+1)-Q i)-L*(X i*(P (i+1)-P i))) := by
      apply sum_congr rfl
      intro i _
      unfold diff
      ring
    rw [aux,sum_sub_distrib,← mul_sum]
    unfold diff
    rw [p0,q0]
    ring
  rw [e] at h
  exact sub_nonneg.mp h

/-- Pull an imperfect one-step comparison back from the actual assignment
  to the corrected monotone schedule and then sum along the finite path. -/
lemma actual_step (A B U V L e : ℝ)
    (hL : 1≤L)
    (old : A ≤ U+4*e)
    (new : V-2*e ≤ B)
    (cross : L*U ≤ V) (he : 0≤e) :
    A ≤ B/L+6*e := by
  have hp : 0<L := by linarith
  rw [← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith only [new,cross,mul_le_mul_of_nonneg_left old hp.le,
    mul_le_mul_of_nonneg_right hL he]

theorem backward (n : ℕ) (H L : ℕ → ℝ) (eps : ℝ)
    (he : 0≤eps) (hl : ∀ i<n, 1≤L i)
    (step : ∀ i<n, H i ≤ H (i+1)/L i+eps) :
    H 0 ≤ H n/(∏ i ∈ range n, L i)+n*eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold := ih (fun i hi => hl i (by omega)) (fun i hi => step i (by omega))
    have hp : 1≤∏ i ∈ range n, L i := by
      apply Finset.one_le_prod
      intro i hi
      exact hl i (by have := mem_range.mp hi; omega)
    have hp' : 0<∏ i ∈ range n, L i := by linarith
    have ht := div_le_div_of_nonneg_right (step n (by omega)) hp'.le
    rw [add_div,div_div] at ht
    rw [prod_range_succ,Nat.cast_succ]
    have sm : eps/(∏ i ∈ range n, L i) ≤ eps :=
      (div_le_iff₀ hp').mpr (le_mul_of_one_le_right he hp)
    have k : H (n+1)/(L n*(∏ i ∈ range n, L i)) =
        H (n+1)/((∏ i ∈ range n, L i)*L n) := by rw [mul_comm (L n)]
    linarith only [hold,ht,sm,k]

end FreeDisposal

import PowersGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The power surplus at n = 2(R−1)/(D−1). The secant of the power function
is bounded below by integrating the tangent to its derivative at one.
-/

noncomputable section

namespace Future.Model

private lemma tangent {x n : ℝ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    1 + n*(x-1) ≤ x^n := by
  have h := one_add_mul_self_le_rpow_one_add (s := x-1) (by linarith) hn
  rw [show 1+(x-1) = x by ring] at h
  exact h

/-- Subtract an antiderivative of the tangent. Its remainder is monotone,
so the bound holds up to and including b = 0. -/
private lemma secant {A b n : ℝ} (hb : 0 ≤ b) (hA : b ≤ A) (hn : 2 ≤ n) :
    n*(A-b)*(1+(n-1)*((A+b)/2-1)) ≤ A^n-b^n := by
  let f := fun x : ℝ => x^n - n*(x + (n-1)/2*((x-1)*(x-1)))
  let df := fun x : ℝ => n*x^(n-1) - n*(1 + (n-1)/2*(1*(x-1)+(x-1)*1))
  have der : ∀ x, HasDerivAt f (df x) x := by
    intro x
    have i := hasDerivAt_id' x
    have h := i.sub_const 1
    have p := Real.hasDerivAt_rpow_const (x := x) (p := n) (Or.inr (by linarith))
    exact p.sub ((i.add ((h.mul h).const_mul ((n-1)/2))).const_mul n)
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := df) (convex_Ici _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · exact fun x _ => (der x).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have h := mul_le_mul_of_nonneg_left (tangent (n := n-1) hx0 (by linarith))
        (show 0 ≤ n by linarith)
      dsimp [df]
      linarith only [h]
  have h := mono (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr (hb.trans hA)) hA
  dsimp [f] at h
  linarith only [h]

/-- At n = 2Q/L, both endpoints of the secant are close enough to one
to control its midpoint. The proof keeps denominators cleared. -/
private lemma midpoint {A b B n L Q g : ℝ} (hB : B = 8*Q+7) (hQ : 0 < Q)
    (hn : 2 < n) (hnL : n*L = 2*Q) (hA : A < 1) (hba : b ≤ A)
    (gap : B*(1-A) < L) (hg : 4*Q < g) (hgap : g*(A-b) = L+(1-A)) :
    B*(1+(n-1)*((A+b)/2-1)) > B/2+3/2 := by
  have hB0 : 0 < B := by linarith only [hB,hQ]
  have hn0 : 0 < n := by linarith only [hn]
  have small : B*n*(1-A) < 2*Q := by
    linarith only [hnL, mul_lt_mul_of_pos_left gap hn0]
  have spread : B*n*(A-b) < (B+1)/2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*Q by positivity)
    have comp := mul_le_mul_of_nonneg_right hg.le
      (mul_nonneg (mul_pos hB0 hn0).le (sub_nonneg.mpr hba))
    have e₁ := congrArg (fun x : ℝ => B*n*x) hgap
    have e₂ := congrArg (fun x : ℝ => B*x) hnL
    linarith only [small,comp,e₁,e₂]
  have pos := mul_nonneg hB0.le (show 0 ≤ 1-(A+b)/2 by linarith only [hA,hba])
  linarith only [small,spread,pos,hB]

/-- The power exceeds the return by more than nL/B. -/
private lemma surplus {A b B n L Q g : ℝ} (hB : B = 8*Q+7) (hQ : 0 < Q)
    (hL : 0 < L) (hn : 2 < n) (hnL : n*L = 2*Q) (hA : A < 1)
    (hb : 0 ≤ b) (hba : b ≤ A) (gap : B*(1-A) < L) (hg : 4*Q < g)
    (hgap : g*(A-b) = L+(1-A)) :
    n*L < ((1+g)*A^n-g*b^n-(1+Q))*B := by
  have hB0 : 0 < B := by linarith only [hB,hQ]
  have hn0 : 0 < n := by linarith only [hn]
  have hg0 : 0 < g := by linarith only [hg,hQ]
  have powA := tangent (hb.trans hba) (show 1 ≤ n by linarith only [hn])
  have mid := midpoint hB hQ hn hnL hA hba gap hg hgap
  have mult : n*(L+(1-A))*(B/2+3/2) < B*g*(A^n-b^n) := by
    calc
      _ < n*(L+(1-A))*(B*(1+(n-1)*((A+b)/2-1))) :=
        mul_lt_mul_of_pos_left mid (mul_pos hn0 (add_pos hL (sub_pos.mpr hA)))
      _ = B*g*(n*(A-b)*(1+(n-1)*((A+b)/2-1))) := by rw [← hgap]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (secant hb hba hn.le) (mul_pos hB0 hg0).le
  have eq := congrArg (fun x : ℝ => B*x) hnL
  linarith only [mul_le_mul_of_nonneg_left powA hB0.le, mult,
    mul_lt_mul_of_pos_left gap hn0, mul_pos hn0 (sub_pos.mpr hA), eq]

/-- Under the local restrictions for a small forecast, a real exponent
simultaneously satisfies the growth and the quantitative price comparisons. -/
theorem parameter {M : Model} (hq : M.q < 1) (large : 7/8 < M.a) (small : M.A < 1)
    (cl : (1-M.a)*(8*M.R) < M.D-M.A)
    (intense : 6*(M.R-1)-8*(1-M.a) < M.g) :
    ∃ n : ℝ, 1 < n ∧ M.R < M.fn n ∧
      n*M.A^(n-1)*(M.D-1) < (M.fn n-M.R)*(8*M.R) := by
  let Q := M.R-1
  let L := M.D-1
  let B := 8*M.R-1
  have hR : 1 < M.R := (one_lt_div M.price).mpr hq
  have hR0 := zero_lt_one.trans hR
  have hQ : 0 < Q := sub_pos.mpr hR
  have hB : B = 8*Q+7 := by dsimp [B,Q]; ring
  have hB7 : 7 < B := by linarith only [hQ,hB]
  have hB0 : 0 < B := by linarith only [hB7]
  have hLQ : L < Q := by
    have hD : M.D < M.R := mul_lt_of_lt_one_right hR0 M.patient
    dsimp [L,Q]
    linarith only [hD]
  have haA : M.a ≤ M.A := mul_le_mul_of_nonneg_left M.ordered hR0.le
  have hb : 0 ≤ M.b := mul_nonneg hR0.le M.low
  have hba : M.b ≤ M.A := mul_le_mul_of_nonneg_left M.lower hR0.le
  have hA0 : 0 ≤ M.A := by linarith only [large,haA]
  have gapA : B*(1-M.a) < L := by
    dsimp [B,L]
    linarith only [cl,haA]
  have gap : B*(1-M.A) < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left haA 1) hB0.le) gapA
  have hL := (mul_pos hB0 (sub_pos.mpr small)).trans gap
  have hg : 4*Q < M.g := by
    have h := mul_lt_mul_of_pos_right hB7 (sub_pos.mpr (haA.trans_lt small))
    change 6*Q-8*(1-M.a) < M.g at intense
    linarith only [intense,h,gapA,hLQ,hQ]
  have hgap : M.g*(M.A-M.b) = L+(1-M.A) := by
    dsimp [L,D,A,b]
    ring
  let n := 2*Q/L
  have hn : 2 < n := (lt_div_iff₀ hL).mpr (by linarith only [hLQ])
  have hn1 : 1 < n := by linarith only [hn]
  have hn0 := zero_lt_one.trans hn1
  have hnL : n*L = 2*Q := div_mul_cancel₀ _ hL.ne'
  have margin : n*L < (M.fn n-M.R)*B := by
    have h := surplus hB hQ hL hn hnL small hb hba gap hg hgap
    rw [show 1+Q = M.R by dsimp [Q]; ring] at h
    exact h
  have hpos : 0 < M.fn n-M.R :=
    pos_of_mul_pos_left ((mul_pos hn0 hL).trans margin) hB0.le
  refine ⟨n,hn1,sub_pos.mp hpos,?_⟩
  calc
    n*M.A^(n-1)*(M.D-1) ≤ n*1*L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hA0 small.le (sub_nonneg.mpr hn1.le)) hn0.le) hL.le
    _ = n*L := by rw [mul_one]
    _ < (M.fn n-M.R)*B := margin
    _ < (M.fn n-M.R)*(8*M.R) := mul_lt_mul_of_pos_left (sub_lt_self _ one_pos) hpos

end Future.Model

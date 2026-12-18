import CountLimit
import CountPolyBound

/-!
# The crossing lies strictly below k + 2/3

A differential comparison with the explicit primitive over [0,1]
gives a strict one-step bound. Pass to the fixed-threshold limit.
-/
open Real Set
noncomputable section
namespace SelectionCounts

def upper (k : ℕ) : ℝ := (k:ℝ)+2/3

theorem upper_gt (k : ℕ) : (k:ℝ) < upper k := by unfold upper; linarith
theorem upper_pos (k : ℕ) : 0 < upper k := by unfold upper; positivity
theorem upper_lt {k n : ℕ} (h : k < n) : upper k < width n k := by
  unfold upper
  linarith only [width_lt h]

private theorem scaled_mass (n k : ℕ) (p A X t : ℝ)
    (he : (1-p)*X=p) :
    mass n k (p*(1-t/A)) = mass n k p * ((1-t/A)^k*(1+t*X/A)^(n-k)) := by
  have hb : 1-p*(1-t/A) = (1-p)*(1+t*X/A) := by
    linear_combination -(t/A) * he
  rw [mass,mass,hb,mul_pow,mul_pow]
  ring

private theorem cdf_progress {n k : ℕ} (h : k < n) {p A X : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (ha : 1 < A) (hx : 0 < X) (he : (1-p)*X=p) :
    ((n:ℝ)+1)*p/A*mass n k p * prim k (n-k:ℕ) A X 1 ≤
    cdf (n+1) k (p*(1-1/A)) - cdf (n+1) k p := by
  let c := ((n:ℝ)+1)*p/A*mass n k p
  let f := fun t : ℝ => cdf (n+1) k (p*(1-t/A)) - c*prim k (n-k:ℕ) A X t
  let g := fun t : ℝ => c*((1-t/A)^k*(1+t*X/A)^(n-k) - poly k (n-k:ℕ) A X t)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h₁ := ((((hasDerivAt_id' t).div_const A).const_sub 1).const_mul p)
    have h₂ := (cdf_deriv_succ h.le (p*(1-t/A))).comp t h₁
    have h₃ := (prim_deriv k (↑(n-k):ℝ) A X t).const_mul c
    convert h₂.fun_sub h₃ using 1 <;> try rfl
    rw [scaled_mass n k p A X t he]
    unfold g c
    ring
  obtain ⟨t,ht,hₜ⟩ := mvt (by norm_num : (0:ℝ)<1) (fun x _ => hd x)
  have hp0 : 0 < A := by linarith
  have hc : 0 < c := by
    have hb := mass_pos h.le hp hp1
    unfold c
    positivity
  have hg : 0 ≤ g t := mul_nonneg hc.le <|
    sub_nonneg.mpr (poly_minor k (n-k) ha hx (Ioo_subset_Icc_self ht))
  have hpos : 0 ≤ f 1-f 0 := by rw [hₜ]; simpa using hg
  have he0 : prim k (n-k:ℕ) A X 0 = 0 := by simp [prim]
  simp only [f,he0,zero_div,sub_zero,mul_one,mul_zero] at hpos
  change c * prim k (n-k:ℕ) A X 1 ≤ _
  linarith only [hpos]

theorem upper_step {n k : ℕ} (hk : 0 < k) (h : k < n) :
    cdf n k (rate n k (upper k)) < cdf (n+1) k (rate (n+1) k (upper k)) := by
  let A : ℝ := (n:ℝ)+4/3
  let X := upper k / ((↑(n-k):ℝ)-1/3)
  let p := rate n k (upper k)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh' : 1 ≤ (↑(n-k):ℝ) := by exact_mod_cast (show 1 ≤ n-k by omega)
  have hr : 0 < (↑(n-k):ℝ)-1/3 := by linarith
  have hr3 : 0 < (↑(n-k):ℝ)*3-1 := by linarith
  have hx : 0 < X := div_pos (upper_pos k) hr
  have ha : 1 < A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := rate_pos h (upper_pos k)
  have hp1 := rate_lt h (upper_pos k).le (upper_lt h)
  have he : ((↑(n-k):ℝ)-1/3)*X=(k:ℝ)+2/3 := by
    unfold X upper
    field_simp
  have hA : A=(k:ℝ)+(↑(n-k):ℝ)+4/3 := by rw [Nat.cast_sub h.le]; unfold A; ring
  have hpk : p=upper k/((n:ℝ)+1/3) := by
    unfold p rate width upper
    rw [show 2*(n:ℝ)-k+((k:ℝ)+2/3)=2*((n:ℝ)+1/3) by ring]
    field_simp
  have hX : (1-p)*X=p := by
    rw [hpk]
    have hh : 1-upper k/((n:ℝ)+1/3) = ((↑(n-k):ℝ)-1/3)/((n:ℝ)+1/3) := by
      rw [Nat.cast_sub h.le]
      unfold upper
      field_simp
      ring
    rw [hh]
    unfold X
    field_simp
  have hp' : rate (n+1) k (upper k)=p*(1-1/A) := by
    rw [hpk]
    unfold rate width A upper
    rw [Nat.cast_add,Nat.cast_one]
    rw [show 2*((n:ℝ)+1)-k+((k:ℝ)+2/3) = 2*((n:ℝ)+4/3) by ring]
    field_simp
    ring
  have hprim := prim_bound hk' hh' he hA
  rw [show A-1/3=(n:ℝ)+1 by unfold A;ring] at hprim
  have hb := mass_pos h.le hp hp1
  have ha0 : 0 < A := by linarith
  have hh := mul_lt_mul_of_pos_left hprim
    (show 0 < ((n:ℝ)+1)*p/A*mass n k p by unfold p; positivity)
  rw [show ((n:ℝ)+1)*p/A*mass n k p*(A/((n:ℝ)+1))=p*mass n k p by field_simp] at hh
  have hstep := cdf_progress h hp hp1 ha hx hX
  rw [cdf_step h.le (rate n k (upper k))] at hstep
  rw [hp']
  exact (by unfold p at *; linarith only [hh,hstep])

theorem gap_at_upper {n k : ℕ} (hk : 0 < k) (h : k < n) :
    gap n k (upper k) < 0 :=
  gap_neg_of_increase h (upper_pos k) (fun _ hj => upper_step hk hj)

end SelectionCounts

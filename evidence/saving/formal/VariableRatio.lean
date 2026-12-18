import TailData

/-!
At the benchmark return, a strictly positive gain up to the end of
the flat region gives a sequence of growth factors. No asymptotic
expansion at one is needed. The small current saving gap pays for
a fixed absolute increase in wealth at every step of the sequence.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market
namespace VariableRatio

variable {P : Market} {x y m : ℝ}

private lemma start_id (P : Market) (x : ℝ) :
    P.β*(1-P.δ)*P.startValue x =
      P.B^P.d-(1-P.β)*(P.R-x)^P.d :=
  mul_div_cancel₀ _ (mul_pos P.beta_pos P.gap).ne'

private lemma start_one (P : Market) : (1-P.δ)*P.startValue 1 = P.B^P.d := by
  apply mul_left_cancel₀ P.beta_pos.ne'
  rw [← mul_assoc, start_id]
  change P.B^P.d-(1-P.β)*P.B^P.d = _
  ring

private lemma start_cont (P : Market) : Continuous P.startValue := by
  have h := Real.continuous_rpow_const P.d_pos.le
  exact (continuous_const.sub (continuous_const.mul
    (h.comp (continuous_const.sub continuous_id)))).div_const _

private def excess (P : Market) (x : ℝ) :=
  P.startValue x - P.startValue 1

private lemma excess_id (P : Market) (x : ℝ) :
    (P.β*(1-P.δ))*excess P x = (1-P.β)*(P.B^P.d-(P.R-x)^P.d) := by
  unfold excess
  rw [mul_sub,start_id,mul_assoc,start_one]
  ring

private lemma excess_pos (P : Market) (hx : 1 < x) (hxR : x < P.R) :
    0 < excess P x := by
  have hd : P.R-x < P.B := by unfold B; linarith
  have he := Real.rpow_lt_rpow (sub_nonneg.mpr hxR.le) hd P.d_pos
  apply pos_of_mul_pos_right _ (mul_pos P.beta_pos P.gap).le
  rw [excess_id]
  exact mul_pos (sub_pos.mpr P.beta_lt) (sub_pos.mpr he)

private lemma powers (P : Market) {v : ℝ} (h : 0 < v) :
    v^P.d*v^P.γ = v := by
  rw [← Real.rpow_add h,show P.d+P.γ=1 by unfold d; ring,Real.rpow_one]

/-- The excess at a grid point is no larger than a constant times
its distance in ratio space from the stationary factor one. -/
private lemma excess_upper (P : Market) (hx : 1 < x) (hxR : x < P.R) :
    P.B^P.γ * (P.β*(1-P.δ)) * excess P x ≤ x-1 := by
  have hr := sub_pos.mpr hxR
  have hd : P.R-x ≤ P.B := by unfold B; linarith
  have hm := Real.rpow_le_rpow hr.le hd P.gamma_pos.le
  have ha := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hr.le P.d)
  rw [powers P hr] at ha
  have he : P.B^P.γ * (P.B^P.d-(P.R-x)^P.d) ≤ x-1 := by
    rw [mul_sub,mul_comm (P.B^P.γ),powers P P.B_pos]
    linarith only [ha,show P.B=P.R-1 from rfl]
  rw [mul_assoc,excess_id,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr P.beta_lt.le)).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hx.le) (sub_le_self _ P.beta_pos.le))

/-- The holding comparison bounds the utility cost of stepping up.
Its linear terms match because the return is exactly the benchmark. -/
private lemma delay_loss (eq : P.η*P.B=1-P.δ) (hx : 1 < x) (hxR : x < P.R) :
    P.η*P.startValue 1*(x^P.d-1) ≤ P.B^P.d-(P.R-x)^P.d := by
  have hsum : P.d+P.γ=1 := sub_add_cancel _ _
  have h₁ := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (sub_nonneg.mpr hxR.le) P.B_pos.le hsum
  have h₂ := Real.geom_mean_le_arith_mean2_weighted P.d_pos.le P.gamma_pos.le
    (zero_le_one.trans hx.le) (zero_le_one : (0:ℝ) ≤ 1) hsum
  rw [Real.one_rpow, mul_one, mul_one] at h₂
  have h₃ : P.d*(P.R-x)+P.γ*P.B+(P.d*x+P.γ-1)=P.B := by
    unfold d B
    ring
  have h₄ : (P.η * P.startValue 1)*P.B^P.γ = 1 := by
    apply mul_left_cancel₀ P.B_pos.ne'
    calc
      _ = (P.η*P.B)*P.startValue 1*P.B^P.γ := by ring
      _ = _ := by rw [eq,start_one,powers P P.B_pos,mul_one]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos P.B_pos P.γ)
  rw [mul_right_comm (P.η * _),h₄,one_mul,sub_mul,powers P P.B_pos]
  linarith only [h₁,h₂,h₃]

private lemma lower_residual (eq : P.η*P.B=1-P.δ) (hx : 1 < x) (hxR : x < P.R) :
    P.δ*excess P x ≤ P.startValue x - ((P.R-x)^P.d+P.δ*x^P.d*P.startValue 1) := by
  have h := delay_loss eq hx hxR
  unfold η at h
  unfold excess
  apply le_of_mul_le_mul_left _ P.beta_pos
  linarith only [h,start_id P x]


private lemma top_lt (P : Market) (hm : 0 < m) : P.R-m*P.B < P.R :=
  sub_lt_self _ (mul_pos hm P.B_pos)

private lemma bottom_lt (P : Market) (hm1 : m < 1) : 1 < P.R-m*P.B := by
  have hh := mul_pos (sub_pos.mpr hm1) P.B_pos
  unfold B at hh ⊢
  linarith only [hh]

/-- Below the first bend the best intermediate action is holding.
A positive gain puts the constant-factor continuation above the
value needed to support a switch. -/
private lemma below_growth (hm : 0 < m) (hx : 1 < x)
    (hk : x ≤ P.R-m*P.B) (good : 0 < P.gain m x) :
    P.startValue x < P.growthValue x := by
  have ha : P.aim x m 1 = 1 := by
    apply max_eq_left
    apply (div_le_one (add_pos P.return_pos hm)).mpr
    unfold B at hk
    linarith only [hk]
  have hr := hk.trans_lt (top_lt P hm)
  have hd := SavingTest.denominator (P:=P) (x:=x) ⟨hx.le,hr.le⟩
  have hv : P.growthValue x*(1-P.δ*x^P.d)=(P.R-x)^P.d :=
    div_mul_cancel₀ _ hd.ne'
  have hv' := congrArg (fun a : ℝ => P.β*(1-P.δ)*a) hv
  have hh := start_id P x
  unfold gain at good
  rw [ha, mul_one] at good
  change 0 < (P.R-x)^P.d + P.η*x^P.d*P.growthValue x -
    (P.B^P.d+P.η*((P.R-x)^P.d+P.δ*x^P.d*P.growthValue x)) at good
  unfold η at good
  apply lt_of_mul_lt_mul_left _ (mul_pos P.beta_pos P.gap).le
  linarith only [hv',hh,good]

private lemma start_bound (hm : 0 < m) (hx : 1 < x)
    (hk : x ≤ P.R-m*P.B) (good : 0 < P.gain m x) :
    0 ≤ P.startValue x ∧ P.startValue x ≤ P.ceiling := by
  have hr := hk.trans_lt (top_lt P hm)
  have hp0 := zero_lt_one.trans hx
  have ho : 0 ≤ P.startValue 1 := by
    apply nonneg_of_mul_nonneg_right _ P.gap
    rw [start_one]
    exact Real.rpow_nonneg P.B_pos.le _
  have he := excess_pos P hx hr
  unfold excess at he
  refine ⟨ho.trans (sub_pos.mp he).le, (below_growth hm hx hk good).le.trans ?_⟩
  unfold growthValue ceiling
  rw [← div_eq_inv_mul]
  apply div_le_div₀ (Real.rpow_nonneg P.return_pos.le _)
    (Real.rpow_le_rpow (sub_nonneg.mpr hr.le) (sub_le_self _ hp0.le) P.d_pos.le)
    (sub_pos.mpr P.finite)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp0.le hr.le P.d_pos.le) P.delta_pos.le) _

/-- Pick the next factor by continuity between holding and repeating
the current factor. The strict endpoint signs keep it above one. -/
private lemma choose_next (eq : P.η*P.B=1-P.δ) (hm : 0 < m)
    (hx : 1 < x) (hk : x ≤ P.R-m*P.B) (good : 0 < P.gain m x) :
    ∃ y ∈ Ioo (1:ℝ) x, P.startValue x =
      (P.R-x)^P.d+P.δ*x^P.d*P.startValue y := by
  let F (y : ℝ) := (P.R-x)^P.d+P.δ*x^P.d*P.startValue y
  have hc : Continuous F := continuous_const.add (continuous_const.mul (start_cont P))
  have hR := hk.trans_lt (top_lt P hm)
  have hl : F 1 < P.startValue x :=
    sub_pos.mp ((mul_pos P.delta_pos (excess_pos P hx hR)).trans_le
      (lower_residual eq hx hR))
  have hd := SavingTest.denominator (P:=P) (x:=x) ⟨hx.le,hR.le⟩
  have he := (lt_div_iff₀ hd).mp (below_growth hm hx hk good)
  have hu : P.startValue x < F x := by
    unfold F
    linarith only [he]
  obtain ⟨y,hy,he'⟩ := intermediate_value_Ioo hx.le hc.continuousOn
    (show P.startValue x ∈ Ioo (F 1) (F x) from ⟨hl,hu⟩)
  exact ⟨y,hy,he'.symm⟩

private lemma tie (P : Market) (rec : P.startValue x =
    (P.R-x)^P.d+P.δ*x^P.d*P.startValue y) :
    (P.R-x)^P.d+P.η*x^P.d*P.startValue y =
      P.B^P.d + P.η*P.startValue x := by
  unfold η
  linarith only [congrArg (fun a : ℝ => P.β*a) rec, start_id P x]


/-- Scaling the value premium by this constant makes it at most x-1. -/
private def margin (P : Market) (x : ℝ) :=
  P.B^P.γ * (P.β*(1-P.δ)) * excess P x

private lemma margin_pos (P : Market) (hx : 1 < x) (hxR : x < P.R) :
    0 < margin P x :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos P.B_pos _) (mul_pos P.beta_pos P.gap))
    (excess_pos P hx hxR)

/-- The premium shrinks by at most an inverse factor of x. -/
private lemma carry (eq : P.η*P.B=1-P.δ) (hx : 1 < x) (hxR : x < P.R)
    (hy : 1 < y) (hyR : y < P.R)
    (rec : P.startValue x = (P.R-x)^P.d+P.δ*x^P.d*P.startValue y) :
    margin P x ≤ x*margin P y := by
  have he : excess P x ≤ x^P.d * excess P y := by
    apply le_of_mul_le_mul_left _ P.delta_pos
    apply le_trans (lower_residual eq hx hxR)
    unfold excess
    linarith only [rec]
  have hu := Real.rpow_le_self_of_one_le hx.le P.d_lt.le
  unfold margin
  rw [mul_left_comm x]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hu (excess_pos P hy hyR).le))
    (mul_pos (Real.rpow_pos_of_pos P.B_pos _) (mul_pos P.beta_pos P.gap)).le

/-- Each absolute increase in wealth is at least the initial scaled
premium. This rules out an accumulating finite sequence of switch points. -/
private lemma diverges (eq : P.η*P.B=1-P.δ) (r x : ℕ → ℝ) (base : r 0 = 1)
    (gt : ∀ n, 1 < x n) (lt : ∀ n, x n < P.R)
    (next : ∀ n, r (n+1) = r n*x n)
    (rec : ∀ n, P.startValue (x n) =
      (P.R-x n)^P.d+P.δ*(x n)^P.d*P.startValue (x (n+1))) :
    ∀ k : ℝ, ∃ n, k < r n := by
  let a := margin P (x 0)
  have ha : 0 < a := margin_pos P (gt 0) (lt 0)
  have bound (n : ℕ) :
      0 < r n ∧ a ≤ r n*margin P (x n) ∧ (n:ℝ)*a ≤ r n := by
    induction n with
    | zero => simp [base,a]
    | succ n ih =>
      rw [next n,Nat.cast_succ]
      refine ⟨mul_pos ih.1 (zero_lt_one.trans (gt n)),?_,?_⟩
      · have hc := carry eq (gt n) (lt n) (gt (n+1)) (lt (n+1)) (rec n)
        rw [mul_assoc]
        exact ih.2.1.trans (mul_le_mul_of_nonneg_left hc ih.1.le)
      · have hs : margin P (x n) ≤ x n - 1 := excess_upper P (gt n) (lt n)
        linarith only [ih.2.1,ih.2.2,mul_le_mul_of_nonneg_left hs ih.1.le]
  intro k
  obtain ⟨n,hn⟩ := exists_nat_gt (k/a)
  exact ⟨n,((div_lt_iff₀ ha).mp hn).trans_le (bound n).2.2⟩

/-- Building the sequence needs only the position of the bend and
positivity of gain. The calibration will also pin down the bend. -/
private lemma build (eq : P.η*P.B=1-P.δ) (hm : 0 < m) (hm1 : m < 1)
    (good : ∀ x : ℝ, 1 < x → x ≤ P.R-m*P.B → 0 < P.gain m x) :
    ∃ r x : ℕ → ℝ, P.Steps m r x := by
  let K := P.R-m*P.B
  have ht : K < P.R := top_lt P hm
  have hb : 1 < K := bottom_lt P hm1
  have advance (u : Ioc (1:ℝ) K) :
      ∃ v : Ioc (1:ℝ) K, P.startValue u =
        (P.R-u)^P.d + P.δ*(u:ℝ)^P.d*P.startValue v := by
    obtain ⟨v,hv,he⟩ := choose_next eq hm u.property.1 u.property.2
      (good u u.property.1 u.property.2)
    exact ⟨⟨v,hv.1,hv.2.le.trans u.property.2⟩,he⟩
  choose f hf using advance
  let u : Ioc (1:ℝ) K := ⟨K,hb,le_rfl⟩
  let x (n : ℕ) := (f^[n] u).val
  let r : ℕ → ℝ := Nat.rec (motive:=fun _ => ℝ) 1 (fun n a => a*x n)
  have gt (n : ℕ) : 1 < x n := (f^[n] u).property.1
  have le (n : ℕ) : x n ≤ K := (f^[n] u).property.2
  have next (n : ℕ) : r (n+1) = r n*x n := rfl
  have recu (n : ℕ) : P.startValue (x n) =
      (P.R-x n)^P.d + P.δ*(x n)^P.d*P.startValue (x (n+1)) := by
    unfold x
    rw [Function.iterate_succ_apply']
    exact hf _
  refine ⟨r,x,rfl,gt,le,next,?_,recu,?_,?_⟩
  · exact diverges eq r x rfl gt (fun n => (le n).trans_lt ht) next recu
  · exact fun n => tie P (recu n)
  · exact fun n => start_bound hm (gt n) (le n) (good _ (gt n) (le n))

end VariableRatio

/-- The variable-ratio construction at the benchmark with the unique
coefficient of the intermediate choice in the two-period deviation. -/
theorem variable_ratios {P : Market} {m : ℝ}
    (eq : P.η*P.B=1-P.δ) (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ=P.η*P.R)
    (good : ∀ x : ℝ, 1 < x → x ≤ P.R-m*P.B → 0 < P.gain m x) :
    ∃ r x : ℕ → ℝ, P.Steps m r x := by
  have he : m = P.delayCoefficient := by
    unfold delayCoefficient
    rw [← hp, Real.rpow_rpow_inv hm.le P.gamma_pos.ne']
  subst m
  exact VariableRatio.build eq hm hm1 good

#print axioms variable_ratios
end GlobalStrictSaving.Market

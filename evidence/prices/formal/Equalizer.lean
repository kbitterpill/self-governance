import Profile
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PriceGrid
set_option maxHeartbeats 650000

def payoff (q : ℕ) (x y : ℝ) : ℝ :=
  theta q y * (y-x) + value q x - value q y

def cap (q : ℕ) := payoff q 0 (R q)

lemma onRank {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (q:ℝ) - (i+t) ∈ Ioo 0 (q:ℝ) ∧ (q:ℝ) - (i+t) ≠ 1 := by
  have hk : (i:ℝ)+1 ≤ q := by exact_mod_cast hi
  have hx : (0:ℝ) ≤ i := by positivity
  constructor
  · constructor <;> linarith [ht.1,ht.2]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h|h
  · have hc : (i:ℝ)+1 = q := by exact_mod_cast h
    linarith [ht.1]
  · have hc : (i:ℝ)+1+1 ≤ q := by exact_mod_cast h
    linarith [ht.2]

lemma priceSlope {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => theta q (Y q s (i+1)))
      (-(theta q (Y q t (i+1))-rate q (Y q t (i+1)))) t := by
  have h := rankAux hi (Ioo_subset_Icc_self ht)
  have he : (fun s => theta q (Y q s (i+1))) =ᶠ[𝓝 t]
      (fun s => f q ((q:ℝ)-(i+s))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact theta_f (rankAux hi (Ioo_subset_Icc_self hs))
  rw [Y,theta_f h,rate_f h]
  have hk := (deriv_f (onRank hi ht).1 (onRank hi ht).2).comp t
    (((hasDerivAt_id' t).const_add (i:ℝ)).const_sub (q:ℝ))
  simp only [mul_neg, mul_one] at hk
  exact hk.congr_of_eventuallyEq he

lemma valSlope {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => value q (Y q s (i+1)))
      (rate q (Y q t (i+1)) * (Y q t (i+1)-Y q t i)) t := by
  have hv : HasDerivAt (value q) (rate q (Y q t (i+1))) (Y q t (i+1)) :=
    derivValue (rankAux hi (Ioo_subset_Icc_self ht)) (onRank hi ht).2
  have step := shiftDeriv hi ht
  have comb := hv.comp t step
  exact comb

lemma ratePrev {q i : ℕ} (hi : i+1 < q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rate q (Y q t (i+1)) = theta q (Y q t (i+1+1)) := by
  rw [Y,Y,rate_f (rankAux (by omega : i < q) ht),theta_f (rankAux hi ht)]
  push_cast
  congr 1
  ring

lemma prevSlope {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ w : ℝ, HasDerivAt (fun s => Y q s i) w t ∧
      HasDerivAt (fun s => value q (Y q s i)) (theta q (Y q t (i+1)) * w) t := by
  cases i with
  | zero =>
    refine ⟨0, hasDerivAt_const t (0:ℝ), ?_⟩
    rw [mul_zero]
    exact hasDerivAt_const t (value q 0)
  | succ i =>
    refine ⟨_, shiftDeriv (by omega : i < q) ht, ?_⟩
    rw [← ratePrev hi (Ioo_subset_Icc_self ht)]
    exact valSlope (by omega) ht


lemma zeroSlope {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => payoff q (Y q s i) (Y q s (i+1))) 0 t := by
  obtain ⟨w,hw,hv⟩ := prevSlope hi ht
  have h := (((priceSlope hi ht).mul ((shiftDeriv hi ht).sub hw)).add hv).sub (valSlope hi ht)
  have algebra (x y u v z : ℝ) : -(u-v)*(y-x)+u*(y-x-z) + u*z - v*(y-x) = 0 := by ring
  simp only [Pi.sub_apply] at h
  rw [algebra] at h
  exact h

lemma fixedGap {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    payoff q (Y q t i) (Y q t (i+1)) = payoff q (Y q 0 i) (Y q 0 (i+1)) := by
  have hc : ContinuousOn (fun s => payoff q (Y q s i) (Y q s (i+1))) (Icc 0 1) :=
    ((((contTheta q).comp_continuousOn (shiftCont hi)).mul
      ((shiftCont hi).sub (shiftCont hi.le))).add
        ((contValue q).comp_continuousOn (shiftCont hi.le))).sub
          ((contValue q).comp_continuousOn (shiftCont hi))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a:=0) (b:=t)
     (f' := fun _ => (0:ℝ)) ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
       (fun x hx => zeroSlope hi ⟨hx.1,hx.2.trans_le ht.2⟩) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm


lemma bestGap {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : ℝ} (hx : 0 ≤ x) :
    payoff q x (Y q t (i+1)) ≤ payoff q (Y q t i) (Y q t (i+1)) := by
  have w : value q x ≤ value q (Y q t i) + theta q (Y q t (i+1)) * (x-Y q t i) := by
    cases i with
    | zero =>
      have hk : rate q 0 ≤ theta q (Y q t (0+1)) := by
        rw [Y,theta_f (rankAux hi ht),rate,pzero (posR q).le]
        apply mono_f
        · exact mem_Iic.mpr (by norm_num)
        · exact mem_Iic.mpr (by simp [ht.1])
        simp; linarith [ht.2]
      rw [Y,sub_zero]
      exact (tangent q x 0).trans (by rw [sub_zero];gcongr)
    | succ i =>
      rw [←ratePrev hi ht]
      exact tangent _ _ _
  unfold payoff
  linarith

lemma atCap {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    payoff q (Y q t i) (Y q t (i+1)) = cap q := by
  induction i generalizing t with
  | zero =>
    rw [fixedGap hi ht]
    simp only [Y, Nat.cast_zero, zero_add, fzero, cap]
  | succ i ih =>
    rw [fixedGap hi ht]
    have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have ka : i < q := by omega
    have eq : Y q 1 (i+1) = Y q 0 (i+1+1) := by simp [Y]
    rw [←ih ka h1,←eq]
    apply le_antisymm
    · exact bestGap ka h1 ((planY q h0).2.1 _ (by omega)).1
    rw [eq]
    exact bestGap hi h0 ((planY q h1).2.1 _ ka.le).1


lemma splitRank {s : ℝ} {q : ℕ} (hq : 0 < q) (hs : s ∈ Icc (0:ℝ) q) :
    ∃ i : ℕ, i < q ∧ ∃ t ∈ Icc (0:ℝ) 1, s = i+t := by
  induction q with
  | zero => omega
  | succ j ih =>
    by_cases h : (j:ℝ) ≤ s
    · refine ⟨j, by omega,s-j,⟨by linarith, ?_⟩, by ring⟩
      have hh := hs.2
      push_cast at hh
      linarith
    obtain ⟨i,hi,t,ht,w⟩ := ih (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt hs.1 (lt_of_not_ge h)))
      ⟨hs.1,(lt_of_not_ge h).le⟩
    exact ⟨i,by omega,t,ht,w⟩

lemma capBound {q : ℕ} (hq : 0 < q) {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) :
    payoff q x y ≤ cap q := by
  rcases le_total y (R q) with h|h
  · have A := tangent q x 0
    have B := tangent q (R q) y
    have C := mul_le_mul_of_nonneg_right (rate_mem q 0).2 hx
    have D := mul_le_mul_of_nonneg_right (rate_mem q y).2 (sub_nonneg.mpr h)
    unfold cap payoff
    rw [theta_one h, theta_one le_rfl]
    linarith
  · have hv := fpoint q y
    rw [clip,min_eq_left hy.2,max_eq_right h] at hv
    obtain ⟨i,hi,t,ht,e⟩ := splitRank hq (pointMem q y)
    rw [e] at hv
    have ht' : y = Y q t (i+1) := hv.symm
    rw [ht', ← atCap hi ht]
    exact bestGap hi ht hx

lemma valueFull {q : ℕ} (hq : 0 < q) (t : ℝ) (ht : t ∈ Icc 0 1) :
    value q (Y q t q) = value q 1 := by
  suffices w : f q ((q:ℝ)-1) ≤ Y q t q by
    have u := (planY q ht).2.1 q le_rfl
    rw [eq_comm,←sub_eq_zero, difference]
    trans (∫ _v in Y q t q..1, (0:ℝ))
    swap
    · simp
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    rw [uIoo_of_le u.2] at hv
    have k := hv.1
    have pa : (q:ℝ)-1 ∈ Icc (0:ℝ) q := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      constructor <;> linarith
    have z : (q:ℝ)-1 < point q v := by
      apply ((strict_f q).lt_iff_lt pa (pointMem q v)).mp
      rw [fpoint,clip,min_eq_left hv.2.le]
      exact lt_of_lt_of_le (lt_of_le_of_lt w k) (le_max_right _ _)
    exact (fneg q (by linarith : (q:ℝ)-point q v-1 < 0))
  cases q with
  | zero => omega
  | succ i =>
    rw [Y,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    apply (strict_f _).monotoneOn
    · exact ⟨by positivity,by push_cast; linarith⟩
    · exact rankAux (by omega) ht
    linarith [ht.1]


lemma telescope (q : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range q, payoff q (g i) (g (i+1))) =
      score q (theta q) g - (value q (g q) - value q (g 0)) := by
  rw [← Finset.sum_range_sub (fun i => value q (g i)) q]
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold payoff
  ring

lemma upperDual {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ} (hg : Plan q g) :
    score q (theta q) g ≤ q * cap q + value q 1 - value q 0 := by
  have e : (∑ i ∈ Finset.range q, payoff q (g i) (g (i+1))) ≤
      ∑ _i ∈ Finset.range q, cap q := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact capBound hq (hg.2.1 _ h.le).1 (hg.2.1 _ h)
  rw [telescope,hg.1,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  have b := valueMono q (hg.2.1 _ le_rfl).2
  linarith

lemma exactDual {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc 0 1) :
    score q (theta q) (Y q t) = q * cap q + value q 1 - value q 0 := by
  have e : (∑ i ∈ Finset.range q, payoff q (Y q t i) (Y q t (i+1))) =
      ∑ _i ∈ Finset.range q, cap q := by
    apply Finset.sum_congr rfl
    intro i hi
    exact atCap (Finset.mem_range.mp hi) ht
  rw [telescope,(planY q ht).1,valueFull hq _ ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  linarith


theorem shifted_eq_max (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    score q (theta q) (Y q t) = worst q (theta q) := by
  apply le_antisymm (score_le (theta_good q) (planY q ht))
  apply csSup_le
  · exact ⟨_,Y q t,planY q ht,rfl⟩
  rintro x ⟨p,hp,rfl⟩
  cases q with
  | zero => simp [score]
  | succ n =>
    rw [exactDual (by omega) ht]
    exact upperDual (by omega) hp

theorem lower (q : ℕ) : (∫ x in (0:ℝ)..1, theta q x) - worst q (theta q) = R q := by
  rw [splitArea q (theta_good q)]
  have A : (∫ x in (0:ℝ)..(R q), theta q x) = R q := by
    trans (∫ _x in (0:ℝ)..(R q), (1:ℝ))
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le (posR q).le]
      intro x hx
      exact theta_one hx.2
    simp
  have B : (∫ t in (0:ℝ)..1, score q (theta q) (Y q t)) = worst q (theta q) := by
    trans (∫ _t in (0:ℝ)..1, worst q (theta q))
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      exact shifted_eq_max q ht
    simp
  rw [A,B]
  ring

/-- The largest missed area over monotone profiles in the unit square. The
extremizer is continuous, so imposing left continuity preserves the maximum. -/
theorem sharp (q : ℕ) :
    IsGreatest {x : ℝ | ∃ θ, Good θ ∧ Continuous θ ∧
                x = (∫ s in (0:ℝ)..1, θ s) - worst q θ} ((H q q)⁻¹) ∧
    ∀ θ, Good θ → (∫ s in (0:ℝ)..1, θ s) - worst q θ ≤ (H q q)⁻¹ := by
  refine ⟨⟨⟨theta q,theta_good q,contTheta q, (lower q).symm⟩, ?_⟩,fun _ w => upper q w⟩
  rintro x ⟨g,k,_,rfl⟩
  exact upper q k

#print axioms PriceGrid.sharp

end PriceGrid
end

import Policy
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
A bound on discounted felicity along the sequence of delayed purchases controls
the entire continuation. All comparisons use only the given maximizing choices.
-/

noncomputable section

namespace Future.Model
open Filter
variable {M : Model}

private lemma riseWeak {s w : ℝ} (hs : 0 ≤ s) (hw : s ≤ w) :
    M.W s ≤ M.W w := by
  rcases hw.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (M.strong hs lt).le

/-- Saving everything in the forecast and pricing the temptation at its own
optimizer gives a one-step estimate, even without continuity of W. -/
private lemma savingAll {w : ℝ} (hw : 0 ≤ w) :
    (M.e + M.g * (M.e - M.l)) * M.W (M.R*w) ≤ M.W w + M.g * M.U.u w := by
  have hr : 0 < M.R := one_div_pos.mpr M.price
  have back : M.q * (M.R*w) = w := by
    rw [← mul_assoc, R, mul_one_div, div_self M.price.ne', one_mul]
  have hF := M.future.offer (z := M.R*w) hw (mul_nonneg hr.le hw)
    (by rw [back, sub_self])
  rw [back,sub_self,M.U.zero,zero_add] at hF
  obtain ⟨s,hs,Gs⟩ := M.tempt.get w hw
  have hS : s ≤ M.R*w := by
    apply le_of_mul_le_mul_left _ M.price
    rw [back]
    exact sub_nonneg.mp hs.cash
  have hG : M.G w ≤ M.U.u w + M.l * M.W (M.R*w) := by
    rw [Gs]
    exact add_le_add (M.U.inc hs.cash (sub_le_self _ (mul_nonneg M.price.le hs.save)))
      (mul_le_mul_of_nonneg_left (riseWeak hs.save hS) M.low)
  rw [M.recur w hw]
  linarith only [hF, mul_le_mul_of_nonneg_left hF M.intensity,
    mul_le_mul_of_nonneg_left hG M.intensity]

/-- Convexity extrapolates from the two effective coefficients to D. -/
private lemma boundFn {n : ℝ} (hn : 1 < n) : M.fn n ≤ M.D^n := by
  have hr : 0 < M.R := one_div_pos.mpr M.price
  have hd := add_pos_of_pos_of_nonneg M.ep
    (mul_nonneg M.intensity (sub_nonneg.mpr M.lower))
  have hD : 0 ≤ M.D := (mul_pos hr hd).le
  have hb : 0 ≤ M.b := mul_nonneg hr.le M.low
  have hg : 0 < 1+M.g := by linarith [M.intensity]
  have h := (convexOn_rpow hn.le).2 (Set.mem_Ici.mpr hD) (Set.mem_Ici.mpr hb)
    (one_div_pos.mpr hg).le (div_nonneg M.intensity hg.le)
    (by rw [← add_div, div_self hg.ne'])
  simp only [smul_eq_mul] at h
  rw [show 1/(1+M.g)*M.D + M.g/(1+M.g)*M.b = M.A by
    unfold D b A
    field_simp
    ring] at h
  have h' := mul_le_mul_of_nonneg_left h hg.le
  field_simp at h'
  unfold fn
  linarith only [h']

private lemma affineBound {K ε : ℝ} (hK : 1 < K) (he : 0 < ε) (B C : ℝ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → B + j*C ≤ ε*K^j := by
  have lim : Tendsto (fun j : ℕ => B*((j:ℝ)^0/K^j) + C*((j:ℝ)^1/K^j))
      atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_pow_const_div_const_pow_of_one_lt 0 hK).const_mul B).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 1 hK).const_mul C)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_le_const he)
  refine ⟨N, fun j hj => ?_⟩
  have h := hN j hj
  simp only [pow_one,pow_zero,← mul_div_assoc,mul_one,← add_div] at h
  rw [mul_comm (j : ℝ) C]
  exact (div_le_iff₀ (pow_pos (zero_lt_one.trans hK) _)).mp h

/-- Interpolate between adjacent geometric wealth levels. Multiplying the
upper comparison at index j+1 by δ^(j+1) only costs a fixed factor δ. -/
private lemma interpolate {δ r B C : ℝ} (hr : 0 ≤ r) (hR : 1 < M.R) (hd : 0 < δ)
    (hK : 1 < δ*M.R^r)
    (control : ∀ j : ℕ, δ^j * M.W (M.R^j) ≤ B + j*C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : ℝ, 0 ≤ w → M.W w ≤ L + ε*w^r := by
  have hR0 : 0 < M.R := zero_lt_one.trans hR
  obtain ⟨N,hN⟩ := affineBound hK (mul_pos hd he) (B+C) C
  have L0 := M.positive (pow_pos hR0 N).le
  refine ⟨M.W (M.R^N), L0, fun w hw => ?_⟩
  rcases le_total w (M.R^N) with h|h
  · exact (riseWeak hw h).trans (le_add_of_nonneg_right
      (mul_nonneg he.le (Real.rpow_nonneg hw _)))
  have hw1 : 1 ≤ w := (one_le_pow₀ hR.le).trans h
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hw1 hR
  have hjN : N ≤ j := by
    by_contra! hjN
    exact (not_lt_of_ge ((pow_le_pow_right₀ hR.le hjN).trans h)) hj'
  have hpow : (M.R^r)^j ≤ w^r := by
    rw [← Real.rpow_mul_natCast hR0.le, mul_comm r, Real.rpow_natCast_mul hR0.le]
    exact Real.rpow_le_rpow (pow_pos hR0 _).le hj hr
  refine (riseWeak hw hj'.le).trans (le_add_of_nonneg_of_le L0 ?_)
  apply le_of_mul_le_mul_left _ (pow_pos hd (j+1))
  calc
    δ^(j+1) * M.W (M.R^(j+1)) ≤ B + ((j+1:ℕ):ℝ)*C := control (j+1)
    _ = B+C + (j:ℝ)*C := by rw [Nat.cast_add,Nat.cast_one]; ring
    _ ≤ δ*ε*(δ*M.R^r)^j := hN j hjN
    _ = δ^(j+1) * (ε*(M.R^r)^j) := by rw [mul_pow,pow_succ]; ring
    _ ≤ δ^(j+1) * (ε*w^r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow he.le) (pow_pos hd _).le

/-- A discounted delay bound for the felicity function implies the price-tail
hypothesis for every exponent with positive surplus. No separate asymptotic
assumption is placed on the continuation. -/
theorem growth {M : Model} {n : ℝ} (hq : M.q < 1) (delay : M.Delay) (hn : 1 < n)
    (hf : M.R < M.fn n) : 1 < M.D ∧ Future.Price.Tail M.W n := by
  let δ := M.e + M.g*(M.e-M.l)
  have hd : 0 < δ := add_pos_of_pos_of_nonneg M.ep
    (mul_nonneg M.intensity (sub_nonneg.mpr M.lower))
  have hR : 1 < M.R := (one_lt_div M.price).mpr hq
  have hR0 := zero_lt_one.trans hR
  have hn0 := zero_lt_one.trans hn
  have hD : 0 < M.D := mul_pos hR0 hd
  have hpow : M.R < M.D^n := hf.trans_le (boundFn hn)
  have hD1 : 1 < M.D := by
    by_contra! h
    exact (not_lt_of_ge (Real.rpow_le_one hD.le h hn0.le)) (hR.trans hpow)
  have hr : 0 ≤ 1 - 1/n := sub_nonneg.mpr ((div_le_iff₀ hn0).mpr (by linarith))
  have hK : 1 < δ*M.R^(1-1/n) := by
    have hroot : M.R^(1/n) < M.D := by
      apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hR0.le _) hD.le hn0).mp
      rw [one_div,Real.rpow_inv_rpow hR0.le hn0.ne']
      exact hpow
    rw [Real.rpow_sub hR0,Real.rpow_one,← mul_div_assoc,mul_comm δ]
    exact (one_lt_div (Real.rpow_pos_of_pos hR0 _)).mpr hroot
  obtain ⟨C,hC⟩ := delay
  have control : ∀ j : ℕ, δ^j*M.W (M.R^j) ≤ M.W 1 + j*(M.g*C) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have step := mul_le_mul_of_nonneg_left
        (savingAll (M := M) (pow_pos hR0 j).le) (pow_pos hd j).le
      have term := mul_le_mul_of_nonneg_left (hC j) M.intensity
      rw [pow_succ,pow_succ' M.R,Nat.cast_succ]
      change δ^j * (δ * M.W (M.R*M.R^j)) ≤ _ at step
      change M.g*(δ^j*M.U.u (M.R^j)) ≤ _ at term
      linarith only [step,term,ih]
  exact ⟨hD1,fun _ he => interpolate hr hR hd hK control he⟩

end Future.Model

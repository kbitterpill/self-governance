import ContactSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# An interior maximum of a weighted price difference

The crossing gives a lower bound on every price decrease to its left.
This uses only suprema over the two intervals of wealth.
-/

open Set Filter Topology
noncomputable section
namespace Future.Price.Contact

variable {W : ℝ → ℝ} {n z p t s : ℝ}

def price (W : ℝ → ℝ) := curve W (Ici 0)
def score (W : ℝ → ℝ) (n p t : ℝ) :=
  t^(n-1) * (price W t - price W p)

lemma nonempty : (Ici (0:ℝ)).Nonempty := ⟨0,mem_Ici.mpr le_rfl⟩

lemma priced (hn : 1 < n) (tail : Tail W n) (hp : 0 < p) :
    Priced W p (price W p) :=
  lub hn tail nonempty (Subset.refl _) hp

lemma offer (hn : 1 < n) (tail : Tail W n) (hp : 0 < p) {w : ℝ} (hw : 0 ≤ w) :
    W w - p*w ≤ price W p :=
  (priced hn tail hp).1 ⟨w, hw, rfl⟩

lemma ceiling (hn : 1 < n) (tail : Tail W n) (hp : 0 < p) {B : ℝ}
    (h : ∀ w : ℝ, 0 ≤ w → W w - p*w ≤ B) : price W p ≤ B :=
  major hn tail nonempty (Subset.refl _) hp h

lemma cheaper (hn : 1 < n) (tail : Tail W n) (ht : 0 < t)
    (h : t ≤ p) : price W p ≤ price W t := by
  apply ceiling hn tail (ht.trans_le h)
  intro w hw
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h hw) (W w)).trans
    (offer hn tail ht hw)

lemma split (hz : 0 < z) (hn : 1 < n) (tail : Tail W n) (hp : 0 < p)
    (same : curve W (Ico 0 z) p = curve W (Ici z) p) :
    price W p = curve W (Ico 0 z) p ∧ price W p = curve W (Ici z) p := by
  have slo : Ico (0:ℝ) z ⊆ Ici 0 := fun _ hw => hw.1
  have shi : Ici z ⊆ Ici (0:ℝ) := fun _ hw => hz.le.trans hw
  have lo : price W p = curve W (Ico 0 z) p := by
    apply le_antisymm
    · apply ceiling hn tail hp
      intro w hw
      rcases lt_or_ge w z with h|h
      · exact minor hn tail slo hp ⟨hw,h⟩
      rw [same]
      exact minor hn tail shi hp h
    · apply major (S:=Ico (0:ℝ) z) hn tail ⟨0,le_rfl,hz⟩ slo hp
      intro w hw
      exact offer hn tail hp hw.1
  exact ⟨lo,lo.trans same⟩

lemma gain (hz : 0 < z) (hn : 1 < n) (tail : Tail W n)
    (top : price W p = curve W (Ici z) p) (ht : 0 < t) (tp : t ≤ p) :
    price W p + (p-t)*z ≤ price W t := by
  have shi : Ici z ⊆ Ici (0:ℝ) := fun _ hw => hz.le.trans hw
  rw [← le_sub_iff_add_le, top]
  apply major hn tail ⟨z,mem_Ici.mpr le_rfl⟩ shi (ht.trans_le tp)
  intro w hw
  linarith only [offer hn tail ht (shi hw),
    mul_le_mul_of_nonneg_left (mem_Ici.mp hw) (sub_nonneg.mpr tp)]

/-- Every lower price still has all its value on the high side. -/
lemma more_gain (hz : 0 < z) (hn : 1 < n) (tail : Tail W n)
    (top : price W p = curve W (Ici z) p) (hs : 0 < s) (st : s ≤ t) (tp : t ≤ p) :
    price W t + (t-s)*z ≤ price W s := by
  rw [← le_sub_iff_add_le]
  apply ceiling hn tail (hs.trans_le st)
  intro w hw
  rcases le_total w z with h|h
  · linarith only [offer hn tail (hs.trans_le (st.trans tp)) hw,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr tp), gain hz hn tail top hs (st.trans tp)]
  · linarith only [offer hn tail hs hw, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr st)]

lemma score_zero (W : ℝ → ℝ) (hn : 1 < n) (p : ℝ) : score W n p 0 = 0 := by
  simp only [score, Real.zero_rpow (sub_pos.mpr hn).ne', zero_mul]

lemma score_cont (w0 : W 0 = 0) (hn : 1 < n) (tail : Tail W n) (hp : 0 < p) :
    ContinuousOn (score W n p) (Icc 0 p) := by
  have ho := sub_pos.mpr hn
  intro t ht
  rcases (mem_Icc.mp ht).1.eq_or_lt with e|pos
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ := min (ε/2) 1
    have dp : 0 < δ := lt_min (by positivity) zero_lt_one
    obtain ⟨C,_,hC⟩ := bound hn tail dp (min_le_right _ _)
    have near : ContinuousAt (fun t : ℝ => t^(n-1) * C) 0 :=
      (Real.continuousAt_rpow_const 0 _ (Or.inr ho.le)).mul continuousAt_const
    obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp near (ε/2) (by positivity)
    refine ⟨r,hr,?_⟩
    intro t ht tr
    rcases ht.1.eq_or_lt with e|pos
    · subst t; simpa using hε
    have htC := h tr
    rw [Real.dist_eq, Real.zero_rpow ho.ne', zero_mul, sub_zero] at htC
    have htn := Real.rpow_pos_of_pos pos (n-1)
    have bd := ceiling hn tail pos (hC t pos)
    have nn : 0 ≤ price W p := by simpa [w0] using offer hn tail hp (le_refl (0:ℝ))
    have lt : score W n p t < ε := by
      have upper := mul_le_mul_of_nonneg_left (sub_le_self (price W t) nn |>.trans bd) htn.le
      rw [mul_add, mul_div_cancel₀ _ htn.ne'] at upper
      unfold score
      linarith only [upper, (abs_lt.mp htC).2, show δ ≤ ε/2 from min_le_left _ _]
    have nn' : 0 ≤ score W n p t :=
      mul_nonneg htn.le (sub_nonneg.mpr (cheaper hn tail pos ht.2))
    rwa [Real.dist_eq, score_zero W hn p, sub_zero, abs_of_nonneg nn']
  · have cont : ContinuousAt (price W) t :=
      (continuous hn tail nonempty (Subset.refl _)).continuousAt
        (isOpen_Ioi.mem_nhds (mem_Ioi.mpr pos))
    exact ((Real.continuousAt_rpow_const t (n-1) (Or.inl pos.ne')).mul
      (cont.sub continuousAt_const)).continuousWithinAt

lemma peak (w0 : W 0 = 0) (hz : 0 < z) (hn : 1 < n) (tail : Tail W n)
    (hp : 0 < p) (top : price W p = curve W (Ici z) p) :
    ∃ t : ℝ, 0 < t ∧ t ≤ p ∧ price W p < price W t ∧
      ∀ s : ℝ, 0 < s → score W n p s ≤ score W n p t := by
  obtain ⟨t,ht,hit⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le)
    (score_cont w0 hn tail hp)
  have half : 0 < p / 2 := by positivity
  have upper : p / 2 < p := by linarith
  have high := gain hz hn tail top half upper.le
  have inc : price W p < price W (p/2) := by
    linarith only [high, mul_pos (sub_pos.mpr upper) hz]
  have pos : 0 < score W n p t :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos half (n-1)) (sub_pos.mpr inc))
      (hit ⟨half.le,upper.le⟩)
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t; rw [score_zero W hn p] at pos; exact (lt_irrefl _ pos).elim
    · exact e
  have gain' := pos_of_mul_pos_right pos (Real.rpow_nonneg ht0.le (n-1))
  refine ⟨t, ht0, ht.2, sub_pos.mp gain', ?_⟩
  intro s hs
  rcases le_total s p with h|h
  · exact hit ⟨hs.le,h⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.le (n-1))
      (sub_nonpos.mpr (cheaper hn tail hp h))).trans pos.le

end Future.Price.Contact

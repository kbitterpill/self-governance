import Policy
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive prices for an arbitrary continuation

The two envelopes at a given wealth cutoff use a strict lower interval and
a weak upper interval. Neither side is required to attain its supremum.
-/

open Set
noncomputable section
namespace Future.Price.Contact

variable {W : ℝ → ℝ} {n p z : ℝ} {S : Set ℝ}

def values (W : ℝ → ℝ) (S : Set ℝ) (p : ℝ) : Set ℝ :=
  {v | ∃ w ∈ S, v = W w - p*w}

def curve (W : ℝ → ℝ) (S : Set ℝ) (p : ℝ) : ℝ :=
  sSup (values W S p)

/-- A tail hypothesis uniform in wealth gives a remainder uniform in price. -/
lemma bound (hn : 1 < n) (tail : Tail W n) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p → ∀ w : ℝ, 0 ≤ w →
      W w - p*w ≤ C + ε/p^(n-1) := by
  obtain ⟨C, hC, h⟩ := tail ε hε
  refine ⟨C, hC, ?_⟩
  intro p hp w hw
  have ho := sub_pos.mpr hn
  have hn0 : 0 < n := by linarith
  have hq : 0 < 1/n := by positivity
  have hl : 0 ≤ 1-1/n := sub_nonneg.mpr (div_le_self zero_le_one hn.le)
  have hwp := Real.rpow_nonneg hw (1/n)
  have hwr := Real.rpow_nonneg hw (1-1/n)
  have hpp := Real.rpow_pos_of_pos hp (n-1)
  rcases le_total 1 (p*w^(1/n)) with large|small
  · have id : w ^ (1/n) * w ^ (1-1/n) = w := by
      rw [← Real.rpow_add_of_nonneg hw hq.le hl, add_sub_cancel, Real.rpow_one]
    have cmp := mul_le_mul_of_nonneg_right (he.trans large) hwr
    rw [mul_assoc, id] at cmp
    linarith only [cmp, h w hw, div_nonneg hε.le hpp.le]
  · have small' := Real.rpow_le_one (mul_nonneg hp.le hwp) small ho.le
    rw [Real.mul_rpow hp.le hwp, ← Real.rpow_mul hw,
        show (1:ℝ)/n * (n-1) = 1-1/n by field_simp] at small'
    have cmp : ε * w ^ (1-1/n) ≤ ε / p^(n-1) := by
      apply (le_div_iff₀ hpp).2
      linarith only [mul_le_mul_of_nonneg_left small' hε.le]
    linarith only [cmp, h w hw, mul_nonneg hp.le hw]

lemma lub (hn : 1 < n) (tail : Tail W n) (hS : S.Nonempty)
    (hs : S ⊆ Ici 0) (hp : 0 < p) :
    IsLUB (values W S p) (curve W S p) := by
  obtain ⟨w, hw⟩ := hS
  obtain ⟨C, _, hc⟩ := bound hn tail zero_lt_one le_rfl
  apply isLUB_csSup
  · exact ⟨_, w, hw, rfl⟩
  · refine ⟨C+1/p^(n-1), ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hc p hp v (hs hv)

lemma minor (hn : 1 < n) (tail : Tail W n) (hs : S ⊆ Ici 0)
    (hp : 0 < p) {w : ℝ} (hw : w ∈ S) : W w-p*w ≤ curve W S p :=
  (lub hn tail ⟨w,hw⟩ hs hp).1 ⟨w,hw,rfl⟩

lemma major (hn : 1 < n) (tail : Tail W n) (hS : S.Nonempty)
    (hs : S ⊆ Ici 0) (hp : 0 < p) {L : ℝ} (h : ∀ w ∈ S, W w-p*w ≤ L) :
    curve W S p ≤ L := by
  apply (lub hn tail hS hs hp).2
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

lemma continuous (hn : 1 < n) (tail : Tail W n) (hS : S.Nonempty)
    (hs : S ⊆ Ici 0) : ContinuousOn (curve W S) (Ioi 0) := by
  apply ConvexOn.continuousOn isOpen_Ioi
  refine ⟨convex_Ioi (0:ℝ), ?_⟩
  intro x hx y hy a b ha hb hab
  have hp : 0 < a • x + b • y :=
    (convex_Ioi (0:ℝ)) hx hy ha hb hab
  apply major hn tail hS hs hp
  intro w hw
  simp only [smul_eq_mul]
  have l := minor hn tail hs (p:=x) hx hw
  have r := minor hn tail hs (p:=y) hy hw
  linarith only [mul_le_mul_of_nonneg_left l ha, mul_le_mul_of_nonneg_left r hb,
    congrArg (fun s => s * W w) hab]

/-- Equality of the lower and upper suprema at a positive price. -/
lemma crossing (w0 : W 0 = 0) (mon : StrictMonoOn W (Ici 0)) (hz : 0 < z)
    (hn : 1 < n) (tail : Tail W n) :
    ∃ p : ℝ, 0 < p ∧ curve W (Ico 0 z) p = curve W (Ici z) p := by
  have nlo : (Ico (0:ℝ) z).Nonempty := ⟨0, le_rfl, hz⟩
  have nhi : (Ici z).Nonempty := ⟨z,show z ≤ z from le_rfl⟩
  have slo : Ico (0:ℝ) z ⊆ Ici 0 := fun _ hw => hw.1
  have shi : Ici z ⊆ Ici (0:ℝ) := fun _ hw => hz.le.trans hw
  let u := z+1
  have zu : z < u := by unfold u; linarith
  have up := hz.trans zu
  let l := (W u-W z)/u
  have lp : 0 < l := div_pos (sub_pos.mpr (mon hz.le up.le zu)) up
  have hl : curve W (Ico 0 z) l ≤ curve W (Ici z) l := by
    apply major hn tail nlo slo lp
    intro w hw
    have cmp := minor hn tail shi lp (w:=u) zu.le
    have eq : l*u = W u - W z := div_mul_cancel₀ _ up.ne'
    linarith only [cmp, eq, mul_nonneg lp.le hw.1, mon hw.1 hz.le hw.2]
  obtain ⟨C,hC,h⟩ := bound hn tail zero_lt_one le_rfl
  let r := 1 + l + (C+1)/z
  have rat : 0 ≤ (C+1)/z := by positivity
  have lr : l ≤ r := by unfold r; linarith
  have rp := lp.trans_le lr
  have hr : curve W (Ici z) r ≤ curve W (Ico 0 z) r := by
    apply major hn tail nhi shi rp
    intro w hw
    have cmp := minor hn tail slo rp (w:=0) ⟨le_rfl,hz⟩
    have base := h 1 zero_lt_one w (shi hw)
    rw [Real.one_rpow, div_one] at base
    have eq : (C+1)/z*z=C+1 := div_mul_cancel₀ _ hz.ne'
    have rat' := mul_le_mul_of_nonneg_left (show z ≤ w from hw) rat
    have pos := mul_nonneg lp.le (show 0 ≤ w from shi hw)
    unfold r at *
    rw [w0] at cmp
    linarith only [cmp,base,eq,rat',pos]
  have domain : Icc l r ⊆ Ioi (0:ℝ) := fun _ hw => lp.trans_le hw.1
  have cont := ((continuous hn tail nlo slo).sub (continuous hn tail nhi shi)).mono domain
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc lr cont
    (show (0:ℝ) ∈ Icc (curve W (Ico 0 z) l - curve W (Ici z) l)
      (curve W (Ico 0 z) r - curve W (Ici z) r) from
      ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hr⟩)
  exact ⟨p,domain hp,sub_eq_zero.mp eq⟩

end Future.Price.Contact

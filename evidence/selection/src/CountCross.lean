import CountDeriv

/-!
# The unique positive crossing

An endpoint expansion of R at zero is dispensable. A second crossing
would give, by three mean value comparisons, three ordered interior
points where R is respectively ≥ 1, ≤ 1 and ≥ 1. This is impossible
for a strictly single-peaked function, including a peak at the boundary.
-/
open Real Set
noncomputable section
namespace SelectionCounts

theorem R_rises {n k : ℕ} (hk : 0 < k) (h : k < n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < width n k) (hm : b ≤ k+2) :
    R n k a < R n k b := by
  obtain ⟨x,hx,hd⟩ := mvt (f := R n k)
    (g := fun x => R n k x*x*((k:ℝ)+2-x)/(width n k ^ 2-x^2)) hab
    (fun t ht => R_deriv hk h (ha.trans_le ht.1) (ht.2.trans_lt hb))
  have h0 := ha.trans hx.1
  have h1 := hx.2.trans hb
  have hp := R_pos h h0 h1
  have hq := square_pos h0 h1
  have h2 := sub_pos.mpr (hx.2.trans_le hm)
  have h3 := sub_pos.mpr hab
  apply sub_pos.mp
  rw [hd]
  positivity

theorem R_falls {n k : ℕ} (hk : 0 < k) (h : k < n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < width n k) (hm : k+2 ≤ a) :
    R n k b < R n k a := by
  obtain ⟨x,hx,hd⟩ := mvt (f := R n k)
    (g := fun x => R n k x*x*((k:ℝ)+2-x)/(width n k ^ 2-x^2)) hab
    (fun t ht => R_deriv hk h (ha.trans_le ht.1) (ht.2.trans_lt hb))
  have h0 := ha.trans hx.1
  have h1 := hx.2.trans hb
  have hp := R_pos h h0 h1
  have hq := square_pos h0 h1
  have h2 := sub_neg.mpr (hm.trans_lt hx.1)
  apply sub_neg.mp
  rw [hd]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) <| div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hp h0) h2) hq

private theorem gap_slope {n k : ℕ} (h : k < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ width n k) :
    ∃ x ∈ Ioo a b, pm k x*(1-R n k x) = (gap n k b-gap n k a)/(b-a) := by
  exact exists_hasDerivAt_eq_slope (gap n k) (fun x => pm k x*(1-R n k x)) hab
    ((gap_cont h).mono (Set.Icc_subset_Icc ha hb))
    (fun x hx => gap_deriv h (ha.trans_lt hx.1) (hx.2.trans_le hb))

private theorem R_high {n k : ℕ} (h : k < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ width n k) (hf : gap n k b ≤ gap n k a) :
    ∃ x ∈ Ioo a b, 1 ≤ R n k x := by
  obtain ⟨x,hx,hd⟩ := gap_slope h ha hab hb
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr hab.le)
  rw [← hd] at hn
  exact ⟨x,hx,sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (pm_pos _ (ha.trans_lt hx.1)))⟩

private theorem R_low {n k : ℕ} (h : k < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ width n k) (hf : gap n k a ≤ gap n k b) :
    ∃ x ∈ Ioo a b, R n k x ≤ 1 := by
  obtain ⟨x,hx,hd⟩ := gap_slope h ha hab hb
  have hn := div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hab.le)
  rw [← hd] at hn
  exact ⟨x,hx,sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (pm_pos _ (ha.trans_lt hx.1)))⟩

private theorem no_return {n k : ℕ} (hk : 0 < k) (h : k < n) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ width n k)
    (hab' : gap n k b ≤ gap n k a) (hbc' : gap n k b ≤ gap n k c)
    (hcd' : gap n k d ≤ gap n k c) : False := by
  obtain ⟨x,hx,hx'⟩ := R_high h ha hab (hbc.le.trans (hcd.le.trans hd)) hab'
  obtain ⟨y,hy,hy'⟩ := R_low h (ha.trans hab.le) hbc (hcd.le.trans hd) hbc'
  obtain ⟨z,hz,hz'⟩ := R_high h ((ha.trans hab.le).trans hbc.le) hcd hd hcd'
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have hx0 := ha.trans_lt hx.1
  have hz1 := hz.2.trans_le hd
  rcases le_total y ((k:ℝ)+2) with hm|hm
  · exact (not_lt_of_ge (hy'.trans hx')) (R_rises hk h hx0 hxy (hyz.trans hz1) hm)
  · exact (not_lt_of_ge (hy'.trans hz')) (R_falls hk h (hx0.trans hxy) hyz hz1 hm)

structure Crossing (n k : ℕ) (y : ℝ) : Prop where
  left : (k:ℝ) < y
  right : y < upper k
  zero : gap n k y = 0
  before : ∀ x : ℝ, 0 < x → x < y → 0 < gap n k x
  after : ∀ x : ℝ, y < x → x ≤ width n k → gap n k x < 0

theorem crossing {n k : ℕ} (hk : 0 < k) (h : k < n) :
    ∃ y : ℝ, Crossing n k y := by
  have hk0 : 0 < (k:ℝ) := by positivity
  have hku := upper_gt k
  have hum := upper_lt h
  have h1 := gap_at_capacity hk h
  have h2 := gap_at_upper hk h
  have hc := (gap_cont h).mono (Set.Icc_subset_Icc hk0.le hum.le)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc' hku.le hc (show (0:ℝ) ∈
    Icc (gap n k (upper k)) (gap n k k) from ⟨h2.le,h1.le⟩)
  have hl : (k:ℝ) < y := lt_of_le_of_ne hy.1 (by intro he; rw [← he] at hz; linarith)
  have hr : y < upper k := lt_of_le_of_ne hy.2 (by intro he; rw [he] at hz; linarith)
  refine ⟨y,hl,hr,hz,?_,?_⟩
  · intro x hx hxy
    by_contra! hh
    exact no_return hk h le_rfl hx hxy hr hum.le (by rw [gap_zero]; exact hh)
      (by rw [hz]; exact hh) (by rw [hz]; exact h2.le)
  · intro x hyx hxm
    by_contra! hh
    have hxm' : x < width n k := lt_of_le_of_ne hxm (by
      intro he
      rw [he] at hh
      exact not_lt_of_ge hh (gap_end h))
    exact no_return hk h hk0.le hl hyx hxm' le_rfl (by rw [hz]; exact h1.le)
      (by rw [hz]; exact hh) ((gap_end h).le.trans hh)

theorem unique_crossing {n k : ℕ} (hk : 0 < k) (h : k < n) :
    ∃! y : ℝ, 0 < y ∧ y ≤ width n k ∧ gap n k y = 0 := by
  obtain ⟨y,hy⟩ := crossing hk h
  refine ⟨y,⟨lt_trans (by positivity) hy.left,(hy.right.trans (upper_lt h)).le,hy.zero⟩,?_⟩
  rintro x ⟨hx,hxm,hz⟩
  rcases lt_trichotomy x y with hl|he|hr
  · exact False.elim ((hy.before x hx hl).ne hz.symm)
  · exact he
  · exact False.elim ((hy.after x hr hxm).ne hz)

end SelectionCounts

import BlockData

/-!
Optimality of the policy across all geometric action intervals. We include
the upper endpoint using the tie at normalized wealth one. Increasing
differences then make deviations in a more distant interval no better
than its nearest endpoint. Only the local choice and value data are used.
-/

open Set
namespace GlobalStrictSaving.Market

variable {P : Market} {x : ℝ} {a F g W : ℝ → ℝ}

namespace ActionBlocks

/-- Moving a fixed distance right raises concave utility by less when
starting farther to the right. This includes zero consumption. -/
private lemma increment (P : Market) {z u v : ℝ}
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    z^P.d + (z+u+v)^P.d ≤ (z+u)^P.d + (z+v)^P.d := by
  by_cases he : u + v = 0
  · have hu0 : u = 0 := by linarith
    simp [hu0]
  have hs : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm he)
  let s := u/(u+v)
  let t := v/(u+v)
  have hst : s+t=1 := by unfold s t; field_simp
  have hs0 : 0 ≤ s := div_nonneg hu hs.le
  have ht0 : 0 ≤ t := div_nonneg hv hs.le
  have hm : 0 ≤ z+u+v := add_nonneg (add_nonneg hz hu) hv
  have h₁ : s*z+t*(z+u+v)=z+v := by unfold s t; field_simp; ring
  have h₂ : t*z+s*(z+u+v)=z+u := by unfold s t; field_simp; ring
  have hc := (Real.concaveOn_rpow P.d_pos.le P.d_lt.le).2
    (show z ∈ Ici (0:ℝ) from hz) (show z+u+v ∈ Ici (0:ℝ) from hm)
  have hc₁ := hc hs0 ht0 hst
  have hc₂ := hc ht0 hs0 (by rw [add_comm, hst])
  simp only [smul_eq_mul, h₁, h₂] at hc₁ hc₂
  calc
    _ = (s+t)*(z^P.d+(z+u+v)^P.d) := by rw [hst, one_mul]
    _ ≤ _ := by linarith only [hc₁, hc₂]

/-- The advantage of a larger saving action is nondecreasing in wealth. -/
private lemma crossing {k l s t : ℝ} (hkl : k ≤ l) (hst : s ≤ t)
    (ht : t ≤ P.R*k) (W : ℝ → ℝ) :
    P.score W k t - P.score W k s ≤ P.score W l t - P.score W l s := by
  have h := increment P (sub_nonneg.mpr ht) (sub_nonneg.mpr hst)
    (mul_nonneg P.return_pos.le (sub_nonneg.mpr hkl))
  rw [show P.R*k-t+(t-s)+P.R*(l-k)=P.R*l-s by ring,
      show P.R*k-t+(t-s)=P.R*k-s by ring,
      show P.R*k-t+P.R*(l-k)=P.R*l-t by ring] at h
  unfold score
  linarith only [h]

/-- Normalize the wealth and action by the same grid power. -/
private lemma scale (h : P.Block x a F) (d : P.Grid x a F g W)
    (n : ℤ) {w v : ℝ} (hv : v ∈ Ico 1 x) (ha : v ≤ P.R*w) :
    P.score W (x^n*w) (x^n*v) = (x^n)^P.d * P.score F w v := by
  have hx := zero_lt_one.trans h.gt
  unfold score
  rw [d.value n v hv, show P.R*(x^n*w)-x^n*v=x^n*(P.R*w-v) by ring,
      Real.mul_rpow (zpow_pos hx n).le (sub_nonneg.mpr ha)]
  ring

/-- At wealth x^n the upper endpoint of the action interval has exactly
the value of the local prescription at normalized wealth one. -/
private lemma tie (h : P.Block x a F) (d : P.Grid x a F g W) (n : ℤ) :
    P.score W (x^n) (x^n * a 1) = P.score W (x^n) (x^(n+1)) := by
  have hx := zero_lt_one.trans h.gt
  have hw : (1:ℝ) ∈ Icc (1/x) 1 := ⟨(div_le_one hx).mpr h.gt.le, le_rfl⟩
  have ht := scale h d n (h.mem 1 hw) (h.affordable 1 hw)
  rw [mul_one, h.tie] at ht
  have hv := d.value (n+1) 1 ⟨le_rfl, h.gt⟩
  rw [mul_one, zpow_add_one₀ hx.ne', Real.mul_rpow (zpow_pos hx n).le hx.le] at hv
  rw [ht]
  unfold score
  rw [zpow_add_one₀ hx.ne', hv, show P.R*x^n-x^n*x=x^n*(P.R-x) by ring,
      Real.mul_rpow (zpow_pos hx n).le (sub_nonneg.mpr h.lt.le)]
  ring

/-- Local optimality on the half-open action interval. -/
private lemma inside (h : P.Block x a F) (d : P.Grid x a F g W)
    (n : ℤ) {w y : ℝ} (hw : w ∈ Icc (1/x) 1)
    (hy : y ∈ Ico (x^n) (x^(n+1))) (hf : y ≤ P.R*(x^n*w)) :
    P.score W (x^n*w) y ≤ P.score W (x^n*w) (x^n*a w) := by
  have hx := zero_lt_one.trans h.gt
  have hr := zpow_pos hx n
  have hq : y / x^n ∈ Ico 1 x := by
    refine ⟨(one_le_div hr).mpr hy.1, (div_lt_iff₀' hr).mpr ?_⟩
    simpa only [zpow_add_one₀ hx.ne'] using hy.2
  have hqa : y/x^n ≤ P.R*w := (div_le_iff₀' hr).mpr (by
    rw [mul_left_comm]
    exact hf)
  have hh := mul_le_mul_of_nonneg_left (h.best w hw _ hq hqa)
    (Real.rpow_pos_of_pos hr P.d).le
  rw [← scale h d n hq hqa, ← scale h d n (h.mem w hw) (h.affordable w hw),
      mul_div_cancel₀ _ hr.ne'] at hh
  exact hh

/-- The upper endpoint also loses whenever it is affordable. Compare
it first with the tied action from wealth x^n, then optimize locally. -/
private lemma closedBest (h : P.Block x a F) (d : P.Grid x a F g W)
    (n : ℤ) {w y : ℝ} (hw : w ∈ Icc (1/x) 1)
    (hy : y ∈ Icc (x^n) (x^(n+1))) (hf : y ≤ P.R*(x^n*w)) :
    P.score W (x^n*w) y ≤ P.score W (x^n*w) (x^n*a w) := by
  rcases hy.2.eq_or_lt with rfl | ht
  · have hx := zero_lt_one.trans h.gt
    have hr := zpow_pos hx n
    have hw1 : (1:ℝ) ∈ Icc (1/x) 1 := ⟨hw.1.trans hw.2, le_rfl⟩
    have h1 := h.mem 1 hw1
    have hmem : x^n*a 1 ∈ Ico (x^n) (x^(n+1)) := by
      rw [zpow_add_one₀ hx.ne']
      exact ⟨le_mul_of_one_le_right hr.le h1.1, mul_lt_mul_of_pos_left h1.2 hr⟩
    have hle := mul_le_of_le_one_right hr.le hw.2
    have hcross := crossing hle hmem.2.le hf W
    rw [tie h d n, sub_self] at hcross
    exact (sub_nonpos.mp hcross).trans (inside h d n hw hmem (hmem.2.le.trans hf))
  · exact inside h d n hw ⟨hy.1, ht⟩ hf

/-- At and above the right wealth threshold move to the larger endpoint. -/
private lemma up (h : P.Block x a F) (d : P.Grid x a F g W) (n : ℤ)
    {k y : ℝ} (hk : x^n ≤ k) (hy : y ∈ Icc (x^n) (x^(n+1))) :
    P.score W k y ≤ P.score W k (x^(n+1)) := by
  have hx := zero_lt_one.trans h.gt
  have hr := zpow_pos hx n
  have hf : x^(n+1) ≤ P.R*x^n := by
    rw [zpow_add_one₀ hx.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right h.lt.le hr.le
  have hw1 : (1:ℝ) ∈ Icc (1/x) 1 := ⟨(div_le_one hx).mpr h.gt.le, le_rfl⟩
  have hv := closedBest h d n hw1 hy (by simpa using hy.2.trans hf)
  rw [mul_one, tie h d n] at hv
  exact sub_nonneg.mp ((sub_nonneg.mpr hv).trans (crossing hk hy.2 hf W))

/-- At and below the left wealth threshold move to the smaller endpoint. -/
private lemma down (h : P.Block x a F) (d : P.Grid x a F g W) (n : ℤ)
    {k y : ℝ} (hk : k ≤ x^(n-1)) (hy : y ∈ Icc (x^n) (x^(n+1)))
    (hf : y ≤ P.R*k) :
    P.score W k y ≤ P.score W k (x^n) := by
  have hx := zero_lt_one.trans h.gt
  have he : x^n*(1/x) = x^(n-1) := by rw [one_div, zpow_sub_one₀ hx.ne']
  have hw : 1/x ∈ Icc (1/x) 1 := ⟨le_rfl, (div_le_one hx).mpr h.gt.le⟩
  have hv := closedBest h d n hw hy
    (hf.trans (mul_le_mul_of_nonneg_left (by rwa [he]) P.return_pos.le))
  rw [he, h.start, mul_one] at hv
  exact sub_nonpos.mp ((crossing hk hy.1 hf W).trans (sub_nonpos.mpr hv))

end ActionBlocks

/-- No feasible positive deviation can improve the prescribed action.
The middle action interval contains the prescription. In each successive
interval the preferred endpoint belongs to the preceding one. -/
theorem grid_optimal {P : Market} {x : ℝ} {a F g W : ℝ → ℝ}
    (h : P.Block x a F) (d : P.Grid x a F g W)
    (covers : ∀ k : ℝ, 0 < k → ∃ n : ℤ, ∃ v ∈ Set.Ico (1:ℝ) x, k = x^n*v)
    {k y : ℝ} (hk : 0 < k) (hy : 0 < y) (hyk : y ≤ P.R*k) :
    P.score W k y ≤ P.score W k (g k) := by
  have hx := zero_lt_one.trans h.gt
  obtain ⟨n, v, hv, he⟩ := covers k hk
  have hr := zpow_pos hx n
  have hlo : x^n ≤ k := by
    rw [he]
    exact le_mul_of_one_le_right hr.le hv.1
  have hhi : k ≤ x^(n+1) := by
    rw [he, zpow_add_one₀ hx.ne']
    exact mul_le_mul_of_nonneg_left hv.2.le hr.le
  have hbudget : x^(n+1) ≤ P.R*k := by
    rw [zpow_add_one₀ hx.ne', mul_comm]
    exact mul_le_mul h.lt.le hlo hr.le P.return_pos.le
  let Good (i : ℤ) : Prop :=
    ∀ z ∈ Icc (x^i) (x^(i+1)), z ≤ P.R*k → P.score W k z ≤ P.score W k (g k)
  have mid : Good (n+1) := by
    intro z hz hf
    have hw : v/x ∈ Icc (1/x) 1 :=
      ⟨(div_le_div_iff_of_pos_right hx).mpr hv.1, (div_le_one hx).mpr hv.2.le⟩
    have hfac : x^(n+1)*(v/x) = k := by
      rw [he, zpow_add_one₀ hx.ne', mul_assoc, mul_div_cancel₀ _ hx.ne']
    have hact : x^(n+1)*a (v/x) = g k := by
      rw [he, d.choose n v hv, zpow_add_one₀ hx.ne', mul_assoc]
    have hb := ActionBlocks.closedBest h d (n+1) hw hz (by rwa [hfac])
    rwa [hfac, hact] at hb
  have all (m : ℤ) : Good m := by
    refine Int.inductionOn' (motive := Good) m (n+1) mid ?_ ?_
    · intro i hi ih z hz hf
      have hbase : k ≤ x^(i+1-1) := by
        rw [add_sub_cancel_right]
        exact hhi.trans (zpow_le_zpow_right₀ h.gt.le hi)
      have hend : x^(i+1) ∈ Icc (x^i) (x^(i+1)) :=
        ⟨zpow_le_zpow_right₀ h.gt.le (by omega), le_rfl⟩
      exact (ActionBlocks.down h d (i+1) hbase hz hf).trans
        (ih _ hend (hz.1.trans hf))
    · intro i hi ih z hz _
      have hbase : x^(i-1) ≤ k :=
        (zpow_le_zpow_right₀ h.gt.le (by omega : i-1 ≤ n)).trans hlo
      have hend : x^i ∈ Icc (x^i) (x^(i+1)) :=
        ⟨le_rfl, zpow_le_zpow_right₀ h.gt.le (by omega)⟩
      have hb := ActionBlocks.up h d (i-1) hbase hz
      rw [sub_add_cancel] at hb
      exact hb.trans (ih _ hend ((zpow_le_zpow_right₀ h.gt.le hi).trans hbudget))
  obtain ⟨m, u, hu, hrep⟩ := covers y hy
  apply all m y _ hyk
  rw [hrep, zpow_add_one₀ hx.ne']
  exact ⟨le_mul_of_one_le_right (zpow_pos hx m).le hu.1,
    mul_le_mul_of_nonneg_left hu.2.le (zpow_pos hx m).le⟩

#print axioms grid_optimal

end GlobalStrictSaving.Market

import BlockData

/-!
Local accounting for a repeated block. The current action in units of
the lower endpoint is x times the aim at k / x. The next such aim is
one, because the first aim lands at or below the bend. These formulas
also cover a block whose increasing part is empty.
-/

noncomputable section
open Set
namespace GlobalStrictSaving.Market
namespace BlockShape

variable {P : Market} {x m k w : ℝ}

private lemma pivot_gt_one (r : P.Root x m) : 1 < P.pivot x m := by
  apply (lt_div_iff₀ (mul_pos r.mpos P.return_pos)).mpr
  have hxm : m < x := r.mlt.trans r.gt
  linarith only [mul_pos (sub_pos.mpr r.lt) (sub_pos.mpr hxm)]

private lemma low_aim (r : P.Root x m) (h : k ≤ P.pivot x m) :
    P.aim x m (k/x) = 1 := by
  have hx := zero_lt_one.trans r.gt
  have hk := (le_div_iff₀ (mul_pos r.mpos P.return_pos)).mp h
  apply max_eq_left
  apply (div_le_iff₀ (add_pos P.return_pos r.mpos)).mpr
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul, mul_assoc (m*P.R) (k/x) x, div_mul_cancel₀ _ hx.ne']
  linarith only [hk]

private lemma high_aim (r : P.Root x m) (h : P.pivot x m ≤ k) :
    P.aim x m (k/x) = (m*P.R*(k/x)+x)/(P.R+m) := by
  have hx := zero_lt_one.trans r.gt
  have hk := (div_le_iff₀ (mul_pos r.mpos P.return_pos)).mp h
  apply max_eq_right
  apply (le_div_iff₀ (add_pos P.return_pos r.mpos)).mpr
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul, mul_assoc (m*P.R) (k/x) x, div_mul_cancel₀ _ hx.ne']
  linarith only [hk]

private lemma aim_one_lt (r : P.Root x m) : P.aim x m 1 < x := by
  refine max_lt r.gt ((div_lt_iff₀ (add_pos P.return_pos r.mpos)).mpr ?_)
  have hxm := r.mlt.trans r.gt
  linarith only [mul_pos (sub_pos.mpr hxm) (sub_pos.mpr P.return_gt),
    mul_pos r.mpos (sub_pos.mpr r.gt)]

private lemma aim_le (r : P.Root x m) (h : w ≤ 1) :
    P.aim x m w ≤ P.aim x m 1 := by
  unfold aim
  exact max_le_max le_rfl
    (div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left h (mul_pos r.mpos P.return_pos).le) x)
      (add_pos P.return_pos r.mpos).le)

private lemma aim_lt_resource (r : P.Root x m) (h : 1/x ≤ w) :
    P.aim x m w < P.R*w := by
  have hx := zero_lt_one.trans r.gt
  have hw : 1 < P.R*w := by
    have hi := (one_lt_div hx).mpr r.lt
    calc
      _ < P.R*(1/x) := by rw [← mul_div_assoc,mul_one]; exact hi
      _ ≤ _ := mul_le_mul_of_nonneg_left h P.return_pos.le
  refine max_lt hw ((div_lt_iff₀ (add_pos P.return_pos r.mpos)).mpr ?_)
  linarith only [mul_lt_mul_of_pos_left hw P.return_pos,r.lt]

private lemma growth_id (r : P.Root x m) :
    (P.R-x)^P.d + P.δ*x^P.d*P.growthValue x = P.growthValue x := by
  have hp := SavingTest.denominator (P:=P) (x:=x) ⟨r.gt.le,r.lt.le⟩
  have hm : P.growthValue x * (1-P.δ*x^P.d) = (P.R-x)^P.d :=
    div_mul_cancel₀ _ hp.ne'
  linarith only [hm]

private lemma flat_id (r : P.Root x m) (h : k ≤ P.pivot x m) :
    P.cellV x m k = (P.R*k-x)^P.d+P.δ*x^P.d*P.growthValue x := by
  unfold cellV
  rw [low_aim r h, mul_one, mul_one, growth_id r]


/-- On the increasing segment the second consumption, in the same
units as the first, is m times the first consumption. -/
private lemma bent_id (r : P.Root x m) (hk : 1 ≤ k)
    (h : P.pivot x m ≤ k) :
    P.cellV x m k = (1+P.δ*m^P.d)*((P.R^2*k-x^2)/(P.R+m))^P.d +
      P.δ*x^P.d*(P.δ*x^P.d*P.growthValue x) := by
  have hx := zero_lt_one.trans r.gt
  have hs := add_pos P.return_pos r.mpos
  let c := (P.R^2*k-x^2)/(P.R+m)
  let a := P.aim x m (k/x)
  have hc : P.R*k-x*a = c := by
    unfold c a
    rw [high_aim r h]
    field_simp
    ring
  have hd : x*(P.R*a-x) = m*c := by
    unfold c a
    rw [high_aim r h]
    field_simp
    ring
  have ha : 1 ≤ a := le_max_left _ _
  have hp : 0 ≤ P.R*a-x := by
    linarith only [mul_le_mul_of_nonneg_left ha P.return_pos.le, r.lt]
  have hn : 0 ≤ c := by
    have hpos := aim_lt_resource r (div_le_div_of_nonneg_right hk hx.le)
    change a < P.R*(k/x) at hpos
    rw [← mul_div_assoc] at hpos
    rw [← hc]
    linarith only [(lt_div_iff₀ hx).mp hpos]
  have hpow : x^P.d*(P.R*a-x)^P.d = m^P.d*c^P.d := by
    rw [← Real.mul_rpow hx.le hp, hd, Real.mul_rpow r.mpos.le hn]
  change (P.R*k-x*a)^P.d + P.δ*x^P.d*((P.R*a-x)^P.d+P.δ*x^P.d*P.growthValue x)
    = (1+P.δ*m^P.d)*c^P.d + P.δ*x^P.d*(P.δ*x^P.d*P.growthValue x)
  rw [hc,mul_add (P.δ*x^P.d),mul_assoc P.δ (x^P.d) ((P.R*a-x)^P.d),hpow]
  ring

private lemma bounded_cell (r : P.Root x m) :
    ∃ C : ℝ, ∀ k ∈ Ico 1 x, |P.cellV x m k| ≤ C := by
  have hp := Real.continuous_rpow_const P.d_pos.le
  have ha : Continuous (fun t : ℝ => P.aim x m (t/x)) := by
    unfold aim
    fun_prop
  have hf : Continuous (P.cellV x m) := by
    unfold cellV
    exact (hp.comp ((continuous_const.mul continuous_id).sub (continuous_const.mul ha))).add
      (continuous_const.mul
        ((hp.comp ((continuous_const.mul ha).sub continuous_const)).add continuous_const))
  obtain ⟨k, _, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr r.gt.le)
    hf.abs.continuousOn
  exact ⟨_,fun t ht => h (Ico_subset_Icc_self ht)⟩

end BlockShape

/-- The root certificate gives a well-defined, affordable block and
the stated value on each segment, including a possible tie at the bend. -/
theorem root_shape {P : Market} {x m : ℝ} (r : P.Root x m) : P.Shape x m := by
  have hp := (BlockShape.pivot_gt_one r).le
  refine {
    start := BlockShape.low_aim r hp
    mem := fun _ hw => ⟨le_max_left _ _,(BlockShape.aim_le r hw.2).trans_lt
        (BlockShape.aim_one_lt r)⟩
    affordable := fun _ hw => BlockShape.aim_lt_resource r hw.1
    range := fun _ hw => (BlockShape.aim_le r hw.2).trans r.range
    base := ?_
    flat := fun _ _ h => BlockShape.flat_id r h
    bent := fun _ hk h => BlockShape.bent_id r hk.1 h
    bounded := BlockShape.bounded_cell r
  }
  rw [BlockShape.flat_id r hp, mul_one, BlockShape.growth_id r]

#print axioms root_shape

end GlobalStrictSaving.Market

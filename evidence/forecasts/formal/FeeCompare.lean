import Offer

/-!
# Paying to preserve the saving opportunity

The fee is debited from the initial cash budget only in the open menu.
The two menus are optimized separately at each coefficient. All comparisons
permit tied choices and zero temptation weight.
-/
noncomputable section
namespace Future.Model
variable {M : Model} {p m f a k : ℝ} {A B C E : ℝ → ℝ}

/-- The existence of even one active optimizer rules out a nonpositive
price. This allows the menu theorem to take just the given menu data. -/
lemma Menus.fee_price (V : M.Menus p) : 0 < p := by
  obtain ⟨s,S,_⟩ := V.A.get 0 le_rfl
  by_contra! hp
  have larger : s < s+1 := by linarith
  have cash : 0-p*s ≤ 0-p*(s+1) := by linarith
  have opt := S.opt (s+1) (S.save.trans larger.le) (S.cash.trans cash)
  have strict := mul_lt_mul_of_pos_left (M.strong S.save larger) M.pos
  linarith only [M.U.inc S.cash cash, strict, opt]

/-- At a fixed fee, the net gain divided by the coefficient is increasing
for positive coefficients. This cross-multiplied version includes zero. -/
lemma fee_ratio (hp : 0 < p) (hf : 0 ≤ f) (fm : f ≤ m)
    (ha : 0 ≤ a) (ak : a ≤ k)
    (Al : Value M.U M.W p a A) (Bl : Value M.U M.U.u p a B)
    (Ch : Value M.U M.W p k C) (Eh : Value M.U M.U.u p k E) :
    k * (A (m-f) - B m) ≤ a * (C (m-f) - E m) := by
  have hm := hf.trans fm
  have hm' := sub_nonneg.mpr fm
  have hk := ha.trans ak
  obtain ⟨i,I,ai⟩ := Al.get (m-f) hm'
  obtain ⟨j,J,ej⟩ := Eh.get m hm
  rw [ai, ej]
  rcases le_total (m-f-p*i) (m-p*j) with order | order
  · -- Keep the carries fixed and switch only their coefficients.
    have closed := Bl.offer hm J.save J.cash
    have opened := Ch.offer hm' I.save I.cash
    have util := M.U.inc I.cash order
    linarith only [mul_le_mul_of_nonneg_left closed hk,
      mul_le_mul_of_nonneg_left opened ha,
      mul_nonneg (sub_nonneg.mpr ak) (sub_nonneg.mpr util)]
  · -- Keep the current purchases fixed when switching menus. Compensate
    -- for the budget difference with the change f/p in the carries.
    let h := f/p
    have hh : 0 ≤ h := div_nonneg hf hp.le
    have he : p*h = f := mul_div_cancel₀ _ hp.ne'
    have ij : i ≤ j-h := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [order, he]
    have jo := I.save.trans ij
    have ci : m-p*(i+h) = m-f-p*i := by linarith only [he]
    have cj : m-f-p*(j-h) = m-p*j := by linarith only [he]
    have closed := Bl.offer hm (add_nonneg I.save hh) (by rw [ci]; exact I.cash)
    have opened := Ch.offer hm' jo (by rw [cj]; exact J.cash)
    rw [ci] at closed
    rw [cj] at opened
    have inc := increment M.U.concave I.save ij hh
    rw [sub_add_cancel] at inc
    have premium : M.W i - M.U.u (i+h) ≤ M.W (j-h) - M.U.u j := by
      linarith only [M.rises I.save ij, inc]
    linarith only [mul_le_mul_of_nonneg_left closed hk,
      mul_le_mul_of_nonneg_left opened ha, mul_le_mul_of_nonneg_left premium (mul_nonneg ha hk)]

/-- Both valuations use the same fee f and base budget m. The normalized
acting gain may have either sign. The coefficient in front of that gain
is the long discount divided by the effective acting discount. -/
theorem Menus.fee_compare (V : M.Menus p) (hf : 0 ≤ f) (fm : f ≤ m) :
    (M.e + M.g*(M.e-M.l)) / M.d * (V.active (m-f) - V.closed m) ≤
      (V.planned (m-f) + M.g*(V.planned (m-f) - V.tempted (m-f))) -
      (V.plannedClosed m + M.g*(V.plannedClosed m - V.temptedClosed m)) := by
  have actual := fee_ratio V.fee_price hf fm M.pos.le M.ordered V.A V.B V.C V.E
  have tempted := fee_ratio V.fee_price hf fm M.low M.lower V.I V.J V.C V.E
  have hδ := add_nonneg M.ep.le (mul_nonneg M.intensity (sub_nonneg.mpr M.lower))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ M.pos).mpr
  apply le_of_mul_le_mul_left _ M.ep
  linarith only [mul_le_mul_of_nonneg_left actual hδ,
    mul_le_mul_of_nonneg_left tempted (mul_nonneg M.pos.le M.intensity)]

/-- Every feasible fee accepted at the acting choice is also accepted
when the complete future menus are evaluated before that choice. -/
theorem Menus.fee_accept (V : M.Menus p) (hf : 0 ≤ f) (fm : f ≤ m)
    (accept : V.closed m ≤ V.active (m-f)) :
    V.plannedClosed m + M.g*(V.plannedClosed m - V.temptedClosed m) ≤
      V.planned (m-f) + M.g*(V.planned (m-f) - V.tempted (m-f)) := by
  have hδ := add_nonneg M.ep.le (mul_nonneg M.intensity (sub_nonneg.mpr M.lower))
  exact sub_nonneg.mp ((mul_nonneg (div_nonneg hδ M.pos.le)
    (sub_nonneg.mpr accept)).trans (V.fee_compare hf fm))

#print axioms Future.Model.fee_ratio
#print axioms Future.Model.Menus.fee_compare
#print axioms Future.Model.Menus.fee_accept

end Future.Model

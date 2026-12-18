import PriceDual
import FloorSlopes

noncomputable section
namespace Future.Model
open Price
variable (M : Model) {z n p P t u U T : ℝ}

/-- Comparing two optimizer choices at the forecast weight. -/
lemma forecast_order {i j w v : ℝ}
    (one : Best M.U M.W M.q M.e w i)
    (two : Best M.U M.W M.q M.e v j) (h : w < v) : i ≤ j := by
  let N : Model := { M with d := M.e, pos := M.ep, ordered := le_rfl }
  exact Future.ForecastFloor.saving_order (M := N) one two h

lemma dual_upper (D1 : 1 < M.D) (A1 : M.A < 1)
    (J : Witness M.W z n p P t u)
    (us : Priced M.U.u (M.A*t) U)
    (policy : Best M.U M.W M.q M.e z T) :
    (M.R-M.D)*P ≤ M.R*U + (M.D-1)*p*T := by
  have mr := M.Rpos
  have dpos : 0 < M.D := zero_lt_one.trans D1
  have ap : M.A*t ≤ p := (mul_le_of_le_one_left J.low.le A1.le).trans J.order
  have result : P ≤ (M.R*U + M.D*P + (M.D-1)*p*T)/M.R := by
    apply J.below
    intro w hw wz
    obtain ⟨i,I,F⟩ := M.future.get w hw
    have ord := M.forecast_order I policy wz
    have e := M.tempt.offer hw I.save I.cash
    have h : M.W w ≤ M.U.u (w-M.q*i) + (M.e+M.g*(M.e-M.l))*M.W i := by
      rw [M.recur w hw, F]
      linarith only [mul_le_mul_of_nonneg_left e M.intensity]
    have m : M.U.u (w-M.q*i) - p*(w-M.q*i) ≤ U := by
      linarith only [us.offer I.cash, mul_le_mul_of_nonneg_right ap I.cash]
    apply (le_div_iff₀' mr).2
    have y := mul_le_mul_of_nonneg_left ord (mul_nonneg
      (sub_nonneg.mpr D1.le) J.pos.le)
    have wD : M.R*(M.W w-p*w) ≤ M.R*M.U.u (w-M.q*i) + M.D*M.W i - M.R*p*w := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left h mr.le]
    linarith only [y,wD,mul_le_mul_of_nonneg_left m mr.le,
      mul_le_mul_of_nonneg_left (J.priced.offer I.save) dpos.le,
      congrArg (fun v : ℝ => v*(p*i)) M.Rq]
  linarith only [(le_div_iff₀' mr).mp result]

lemma dual_lower (hn : 1 < n) (hf : M.R < M.fn n) (A1 : M.A < 1)
    (J : Witness M.W z n p P t u)
    (us : Priced M.U.u (M.A*t) U) :
    M.A^(n-1) * (M.R*U) + (M.fn n-M.R)*u ≤
      M.A^(n-1) * ((M.R-M.D)*P) := by
  have hb := M.bpos hn A1 hf
  have ha := mul_pos M.Rpos M.ep
  change 0 < M.A at ha
  have hcap := J.compare _ (mul_pos ha J.low)
  have htmp := J.compare _ (div_pos (mul_pos ha J.low) hb)
  have h := M.dual hb J.peak us hcap htmp
  have nt := J.low
  have eq1 : t/(M.A*t)=M.A⁻¹ := by field_simp
  have eq2 : t/(M.A*t/M.b)=M.b/M.A := by field_simp
  rw [eq1,eq2, Real.inv_rpow ha.le,Real.div_rpow hb.le ha.le] at h
  let C := M.A^(n-1)
  let B := M.b^(n-1)
  have cp : 0 < C := Real.rpow_pos_of_pos ha _
  have ori : M.R*U+(1+M.g)*M.A*(P+u)-M.g*M.b*(P+B/C*u) ≤
      M.R*(P+C⁻¹*u) := h
  have eq : M.fn n=(1+M.g)*M.A*C-M.g*M.b*B := by
    dsimp [fn,C,B]
    rw [Real.rpow_sub_one ha.ne',Real.rpow_sub_one hb.ne']
    field_simp
  rw [eq,M.calcD]
  change C*(M.R*U)+_ ≤ C*_
  have mult : C*M.g*M.b*(P+B/C*u)=C*M.g*M.b*P+M.g*M.b*B*u := by
    field_simp
  have mult2 : C*M.R*(P+C⁻¹*u)=C*M.R*P+M.R*u := by field_simp
  linarith only [mul_le_mul_of_nonneg_left ori cp.le,mult,mult2]

/-- If the same wealth price supports budgets above and below the
wealth being evaluated, every forecast there preserves a positive share. -/
theorem global_share (hn : 1 < n) (hf : M.R < M.fn n) (A1 : M.A < 1)
    (D1 : 1 < M.D)
    (J : Witness M.W z n p P t u)
    (policy : Best M.U M.W M.q M.e z T) :
    (M.fn n-M.R)*z ≤ n*M.A^(n-1)*(M.D-1)*T := by
  have ha : 0 < M.A := mul_pos M.Rpos M.ep
  obtain ⟨v,V⟩ := exists_priced (W := M.U.u) (p := M.A*t)
    (C := P+(t/(M.A*t))^(n-1)*u)
    (fun _ hw => (sub_le_sub (M.above hw) le_rfl).trans (J.compare _ (mul_pos ha J.low) _ hw))
  have up := M.dual_upper D1 A1 J V policy
  have lo := M.dual_lower hn hf A1 J V
  have cp := Real.rpow_pos_of_pos ha (n-1)
  have w : (M.fn n-M.R)*u ≤ M.A^(n-1)*(M.D-1)*p*T := by
    linarith only [lo,mul_le_mul_of_nonneg_left up cp.le]
  apply le_of_mul_le_mul_left _ J.pos
  linarith only [mul_le_mul_of_nonneg_left J.surplus (sub_nonneg.mpr hf.le),
    mul_le_mul_of_nonneg_left w (zero_le_one.trans hn.le)]

end Future.Model

import Policy

/-! Two contacts with one wealth price. All suprema are pointwise bounds.
No continuity of W is required, even at the wealth whose forecast is tested. -/
noncomputable section
namespace Future
namespace Price
variable {W : ℝ → ℝ} {p P C L x : ℝ}

lemma Priced.offer (H : Priced W p P) (hx : 0 ≤ x) : W x - p*x ≤ P :=
  H.1 (show W x - p*x ∈ {v : ℝ | ∃ w : ℝ, 0 ≤ w ∧ v = W w - p*w} from ⟨x,hx,rfl⟩)

lemma Priced.scale (H : Priced W p P) (hC : 0 < C)
    (h : ∀ w : ℝ, 0 ≤ w → C*(W w - p*w) ≤ L) :
    C*P ≤ L := by
  apply (le_div_iff₀' hC).mp
  apply H.2
  rintro v ⟨w,hw,rfl⟩
  exact (le_div_iff₀' hC).mpr (h w hw)

lemma exists_priced (h : ∀ x : ℝ, 0 ≤ x → W x - p*x ≤ C) :
    ∃ v, Priced W p v := by
  let S := {v : ℝ | ∃ w : ℝ, 0 ≤ w ∧ v = W w - p*w}
  refine ⟨sSup S, isLUB_csSup (show S.Nonempty from ⟨_,0,le_rfl,rfl⟩) ?_⟩
  refine ⟨C, ?_⟩
  rintro x ⟨w,hw,rfl⟩
  exact h w hw

end Price
open Price
namespace Model
variable (M : Model) {p P z n t u U s Q L : ℝ}

lemma Rpos : 0 < M.R := div_pos zero_lt_one M.price
lemma Rq : M.R*M.q=1 := div_mul_cancel₀ _ M.price.ne'
lemma calcD : M.D = (1+M.g)*M.A-M.g*M.b := by unfold D A b; ring
lemma smaller : M.D < M.R := by
  unfold D
  exact mul_lt_of_lt_one_right M.Rpos M.patient

lemma bpos (hn : 1 < n) (ha : M.A < 1) (hf : M.R < M.fn n) : 0 < M.b := by
  have z : 0 ≤ M.b := mul_nonneg M.Rpos.le M.low
  have x : 0 < M.A := mul_pos M.Rpos M.ep
  rcases z.eq_or_lt with h|h
  · have f := M.calcD
    unfold fn at hf
    rw [← h, Real.zero_rpow (by linarith)] at hf
    rw [← h] at f
    have e := Real.rpow_le_self_of_le_one x.le ha.le hn.le
    linarith [M.smaller,mul_le_mul_of_nonneg_left e
      (add_nonneg zero_le_one M.intensity)]
  · exact h

lemma discountA : M.A*M.q=M.e := by
  unfold A
  calc
    _ = (M.R*M.q)*M.e := by ring
    _ = _ := by rw [M.Rq,one_mul]

lemma discountB : M.b*M.q=M.l := by
  unfold b
  calc
    _ = (M.R*M.q)*M.l := by ring
    _ = _ := by rw [M.Rq,one_mul]

/-- Fundamental inequality for the value less price times wealth.
Only upper bounds on the negatively weighted term are used. -/
theorem dual (hb : 0 < M.b)
    (wt : Priced M.W t P)
    (us : Priced M.U.u (M.A*t) U)
    (cap : ∀ w : ℝ, 0 ≤ w → M.W w - (M.A*t)*w ≤ Q)
    (temp : ∀ w : ℝ, 0 ≤ w → M.W w - (M.A*t/M.b)*w ≤ L) :
    M.R*U + (1+M.g)*M.A*P - M.g*M.b*L ≤ M.R*Q := by
  have hR := M.Rpos
  have hA : 0 < M.A := mul_pos hR M.ep
  have hs : 0 < 1+M.g := by linarith [M.intensity]
  have basic : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y →
      (1+M.g)*M.A*(M.W y-t*y) ≤ M.R*Q + M.g*(M.R*U + M.b*L)
       - (1+M.g)*M.R*(M.U.u x-(M.A*t)*x) := by
    intro x hx y hy
    let w := x+M.q*y
    have hw : 0 ≤ w := add_nonneg hx (mul_nonneg M.price.le hy)
    have eq : w-M.q*y=x := by dsimp [w]; ring
    have F := M.future.offer hw hy (show 0 ≤ w-M.q*y by rw [eq]; exact hx)
    rw [eq] at F
    obtain ⟨j,J,G⟩ := M.tempt.get w hw
    have upper : M.R*(M.G w-(M.A*t)*w) ≤ M.R*U + M.b*L := by
      have b1 := mul_le_mul_of_nonneg_left (us.offer J.cash) hR.le
      have b2 := mul_le_mul_of_nonneg_left (temp j J.save) hb.le
      rw [mul_sub,show M.b*(M.A*t/M.b*j)=M.A*t*j by field_simp] at b2
      rw [G]
      have a1 : M.R*M.l=M.b := rfl
      linarith only [b1,b2,congrArg (fun v : ℝ => v * M.W j) a1,
        congrArg (fun v : ℝ => v * (M.A*t*j)) M.Rq]
    have fc : M.R*(M.U.u x-(M.A*t)*x) + M.A*(M.W y-t*y) ≤
        M.R*(M.F w-(M.A*t)*w) := by
      have a2 : M.R*M.e=M.A := rfl
      dsimp [w] at F ⊢
      linarith only [mul_le_mul_of_nonneg_left F hR.le,
        congrArg (fun v : ℝ => v * M.W y) a2,
        congrArg (fun v : ℝ => v * (M.A*t*y)) M.Rq]
    have hW := mul_le_mul_of_nonneg_left (cap w hw) hR.le
    rw [M.recur w hw] at hW
    linarith only [hW,mul_le_mul_of_nonneg_left fc hs.le,
      mul_le_mul_of_nonneg_left upper M.intensity]
  have row : (1+M.g)*M.R*U ≤ M.R*Q + M.g*(M.R*U+M.b*L) - (1+M.g)*M.A*P := by
    apply us.scale (mul_pos hs hR)
    intro x hx
    linarith only [wt.scale (mul_pos hs hA) (basic x hx)]
  linarith only [row]

end Model
end Future

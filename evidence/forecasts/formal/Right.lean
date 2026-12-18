import Foresight

noncomputable section
namespace Future.Model
variable (M : Model) {p x y t z h i j m k a : ℝ} {A B C E : ℝ → ℝ}

/-- A quantitative form of the gain from keeping the right to save.
x and z are the fixed current purchase and the next balance. Choosing to
remove the right in exchange for b extra units today would require b
strictly above the stated bound. -/
theorem cash (hp : M.q ≤ p) (hd : M.d < M.q) (hx : 0 ≤ x) (hxz : x < z)
    (one : Best M.U M.W p M.d (x+p*z) z)
    {b : ℝ} (hb : 0 ≤ x+b)
    (take : M.U.u x + M.d*M.W z ≤ M.U.u (x+b) + M.d*M.U.u z) :
    (p-M.q)*(z-x) < (1+p)*b := by
  have pos := M.price.trans_le hp
  have den : 0 < 1+p := by linarith
  let u := (x+p*z)/(1+p)
  have eq : (1+p)*u = x+p*z := by dsimp [u]; field_simp
  have uz : u < z := by
    apply lt_of_mul_lt_mul_left _ den.le
    linarith
  have xu : x < u := by linarith [mul_pos pos (sub_pos.mpr uz)]
  have up := hx.trans xu.le
  have fe : x+p*z-p*u=u := by linarith
  have cmp := one.opt u up (by rw [fe]; exact up)
  rw [fe,add_sub_cancel_right] at cmp
  have wt : M.U.u u ≤ M.U.u (x+b) + M.d*(M.U.u z-M.U.u u) := by
    linarith [mul_le_mul_of_nonneg_left (M.above up) M.pos.le]
  have strict : u-(x+b) ≤ M.d*(z-u) := by
    by_contra! bad
    have s := segment M.U.concave hb
      (show x+b ≤ u by linarith [mul_pos M.pos (sub_pos.mpr uz)]) uz.le
    have gain := sub_pos.mpr (M.U.mono _ _ up uz)
    linarith [mul_lt_mul_of_pos_right bad gain,mul_le_mul_of_nonneg_left wt
      (sub_nonneg.mpr uz.le)]
  have bnd : (p-M.q)*(z-u) < b := by
    linarith [mul_lt_mul_of_pos_right hd (sub_pos.mpr uz)]
  have ident : z-x = (1+p)*(z-u) := by linarith
  rw [ident]
  linarith [mul_lt_mul_of_pos_left bnd den]

variable {M}

theorem Record.premium (D : M.Record p x y t) :
    M.U.u (y+M.q*t) < M.W (y+M.q*t) := by
  have l := D.x₀
  have h := D.grew
  have hd := M.discount (D.p₀.trans_lt D.p₁) D.two D.tail
  have xz : x < y+M.q*t := by linarith [mul_nonneg M.price.le D.two.save]
  by_contra! bad
  have claim := M.cash D.p₀ hd l xz D.one (b := 0) (by linarith)
    (by rw [add_zero]; linarith [mul_le_mul_of_nonneg_left bad M.pos.le])
  linarith [mul_nonneg (sub_nonneg.mpr D.p₀) (sub_nonneg.mpr xz.le)]

/-- Given first-period budget m and price p, A and B are free and
restricted values at lower coefficient a, C and E those at k ≥ a.
The lower free optimizer is i and the upper restricted optimizer j. -/
lemma option_bound (ha : 0 ≤ a) (ak : a ≤ k) (hm : 0 ≤ m)
    (Al : Value M.U M.W p a A) (Bl : Value M.U M.U.u p a B)
    (Ch : Value M.U M.W p k C) (Eh : Value M.U M.U.u p k E)
    (I : Best M.U M.W p a m i) :
    A m - B m + (k-a)*(M.W i-M.U.u i) ≤ C m - E m := by
  obtain ⟨j,J,e⟩ := Eh.get m hm
  have aeq := Al.realized hm I
  rcases le_total i j with l|l
  · linarith [Bl.offer hm I.save I.cash,Ch.offer hm J.save J.cash,
      mul_le_mul_of_nonneg_left (M.rises I.save l) (ha.trans ak)]
  · linarith [Bl.offer hm J.save J.cash,Ch.offer hm I.save I.cash,
      mul_le_mul_of_nonneg_left (M.U.inc J.save l) (sub_nonneg.mpr ak)]

theorem option_mono (ha : 0 ≤ a) (ak : a ≤ k) (hm : 0 ≤ m)
    (Al : Value M.U M.W p a A) (Bl : Value M.U M.U.u p a B)
    (Ch : Value M.U M.W p k C) (Eh : Value M.U M.U.u p k E) :
    A m - B m ≤ C m - E m := by
  obtain ⟨i,I,_⟩ := Al.get m hm
  have h := option_bound ha ak hm Al Bl Ch Eh I
  linarith [mul_nonneg (sub_nonneg.mpr ak) (sub_nonneg.mpr (M.above I.save))]

/-- The auxiliary scalar values refer to the same resources, the same
first price and the two specified continuation opportunities. -/
structure Menus (M : Model) (p : ℝ) where
  active : ℝ → ℝ
  closed : ℝ → ℝ
  planned : ℝ → ℝ
  plannedClosed : ℝ → ℝ
  tempted : ℝ → ℝ
  temptedClosed : ℝ → ℝ
  A : Value M.U M.W p M.d active
  B : Value M.U M.U.u p M.d closed
  C : Value M.U M.W p M.e planned
  E : Value M.U M.U.u p M.e plannedClosed
  I : Value M.U M.W p M.l tempted
  J : Value M.U M.U.u p M.l temptedClosed

/-- Anticipated menu gain is strictly positive even with acting ties.
An acting agent obtains a weak improvement in optimized value. -/
theorem Record.menus (D : M.Record p x y t)
    (signal : (1-M.q)*M.q*t ≤ (p-M.q)*(y-x)) (V : M.Menus p)
    (cash : m = x+p*(y+M.q*t)) :
    V.closed m ≤ V.active m ∧
    V.active m - V.closed m <
      (V.planned m + M.g*(V.planned m-V.tempted m)) -
      (V.plannedClosed m + M.g*(V.plannedClosed m-V.temptedClosed m)) := by
  have hm : 0 ≤ m := by
    rw [cash]
    exact add_nonneg D.x₀ (mul_nonneg (M.price.le.trans D.p₀) D.one.save)
  have one := D.one
  rw [← cash] at one
  constructor
  · obtain ⟨z,Z,b⟩ := V.B.get m hm
    linarith [V.A.offer hm Z.save Z.cash,
      mul_le_mul_of_nonneg_left (M.above Z.save) M.pos.le]
  · have up := option_bound M.pos.le M.ordered hm V.A V.B V.C V.E one
    have lo := option_mono M.low M.lower hm V.I V.J V.C V.E
    have sharp := mul_pos (sub_pos.mpr (D.strict signal)) (sub_pos.mpr D.premium)
    linarith [mul_le_mul_of_nonneg_left lo M.intensity]

end Future.Model

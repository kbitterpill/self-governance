import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A stationary recursive consumption problem. Price p buys one unit of future
wealth. No concavity, differentiability or unique selection is assumed for
the continuation W. Negative arguments can be assigned arbitrary values.
-/
noncomputable section
namespace Future

def Concave (f : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 →
    t * f x + (1-t)*f y ≤ f (t*x+(1-t)*y)

structure Taste where
  u : ℝ → ℝ
  zero : u 0 = 0
  mono : ∀ x y, 0 ≤ x → x < y → u x < u y
  mix : ∀ x y t : ℝ, 0 ≤ x → x < y → 0 < t → t < 1 →
    t * u x + (1-t)*u y < u (t*x+(1-t)*y)

lemma Taste.inc (U : Taste) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : U.u x ≤ U.u y := by
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (U.mono x y hx lt).le

lemma Taste.concave (U : Taste) : Concave U.u := by
  intro x y t hx hy ht ht'
  rcases ht.eq_or_lt with e|h
  · subst t; simp
  rcases ht'.eq_or_lt with e|h'
  · subst t; simp
  rcases lt_trichotomy x y with l|e|l
  · exact (U.mix x y t hx l h h').le
  · subst y; ring_nf; exact le_rfl
  · have m := U.mix y x (1-t) hy l (by linarith) (by linarith)
    ring_nf at m ⊢
    exact m.le

lemma segment {f : ℝ → ℝ} (hf : Concave f) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-y)*f x + (y-x)*f z ≤ (z-x)*f y := by
  rcases (hxy.trans hyz).eq_or_lt with h|h
  · have e := le_antisymm hxy (by linarith)
    subst x; subst z; simp
  have hp : 0 < z-x := by linarith
  have a := hf x z ((z-y)/(z-x)) hx (hx.trans h.le)
    (div_nonneg (sub_nonneg.mpr hyz) hp.le)
    ((div_le_iff₀ hp).2 (by linarith))
  rw [show (z-y)/(z-x)*x + (1-(z-y)/(z-x))*z = y by field_simp; ring] at a
  have m := mul_le_mul_of_nonneg_left a hp.le
  field_simp at m
  linarith

lemma increment {f : ℝ → ℝ} (hf : Concave f) {x y h : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h) :
    f (y+h) - f y ≤ f (x+h) - f x := by
  rcases (show x ≤ y+h by linarith).eq_or_lt with e|e
  · have k : h = 0 := by linarith
    simp [k]
  have a := segment hf hx hxy (show y ≤ y+h by linarith)
  have b := segment hf hx (show x ≤ x+h by linarith) (show x+h ≤ y+h by linarith)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith

/-- At wealth w, saving z maximizes utility at price p and coefficient k.
The choice and all deviations use the same continuation. -/
structure Best (U : Taste) (W : ℝ → ℝ) (p k w z : ℝ) : Prop where
  save : 0 ≤ z
  cash : 0 ≤ w-p*z
  opt : ∀ s : ℝ, 0 ≤ s → 0 ≤ w-p*s →
    U.u (w-p*s) + k * W s ≤ U.u (w-p*z) + k * W z

/-- An indirect value with attainment. The same value function is used
across all budgets at a given continuation coefficient. -/
structure Value (U : Taste) (W : ℝ → ℝ) (q k : ℝ) (F : ℝ → ℝ) : Prop where
  get : ∀ w : ℝ, 0 ≤ w → ∃ z, Best U W q k w z ∧
    F w = U.u (w-q*z) + k * W z

variable {U : Taste} {W F : ℝ → ℝ} {p q d e l w z : ℝ}

lemma Value.offer (V : Value U W q e F) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hc : 0 ≤ w-q*z) :
    U.u (w-q*z) + e * W z ≤ F w := by
  obtain ⟨s,h,eq⟩ := V.get w hw
  rw [eq]
  exact h.opt z hz hc

lemma Value.realized (V : Value U W q e F) (hw : 0 ≤ w)
    (h : Best U W q e w z) :
    F w = U.u (w-q*z) + e * W z := by
  obtain ⟨s,hs,eq⟩ := V.get w hw
  exact le_antisymm (eq.le.trans (h.opt s hs.save hs.cash))
    (V.offer hw h.save h.cash)

/-- q is the ongoing price. d is today's effective discount. e, l and g
are the anticipated effective discount, temptation discount and intensity.
In the paper δ = e + g(e−l). Boundedness enters only the exponential case. -/
structure Model where
  U : Taste
  W : ℝ → ℝ
  q : ℝ
  d : ℝ
  e : ℝ
  l : ℝ
  g : ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  price : 0 < q
  pos : 0 < d
  ordered : d ≤ e
  low : 0 ≤ l
  lower : l ≤ e
  intensity : 0 ≤ g
  patient : e + g*(e-l) < 1
  future : Value U W q e F
  tempt : Value U W q l G
  recur : ∀ w, 0 ≤ w → W w = F w + g * (F w - G w)

namespace Model
variable (M : Model)

lemma ep : 0 < M.e := M.pos.trans_le M.ordered
lemma el : M.e < 1 := by
  have a := mul_nonneg M.intensity (sub_nonneg.mpr M.lower)
  linarith [M.patient]

lemma zero : M.W 0 = 0 := by
  obtain ⟨z,h,F⟩ := M.future.get 0 le_rfl
  obtain ⟨s,k,G⟩ := M.tempt.get 0 le_rfl
  have eq : z = 0 := by nlinarith [M.price, h.save,h.cash]
  have eq' : s = 0 := by nlinarith [M.price, k.save,k.cash]
  subst z; subst s
  have r := M.recur 0 le_rfl
  rw [F,G,mul_zero,sub_zero,M.U.zero] at r
  apply (mul_eq_zero.mp (show (1 - (M.e+M.g*(M.e-M.l))) * M.W 0 = 0 by linarith)).resolve_left
  exact ne_of_gt (sub_pos.mpr M.patient)

end Model
end Future

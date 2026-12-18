import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
/-!
Algebra for "When can buying a restriction hurt?". This file concerns
Theorems 1 and 5. It checks the fixed-price criterion, exact exchange
of two scalar tail losses, ratio implication, pole sufficiency, five-item
lower bound, and one identity in the private learning companion. The passage from
scalar projections to laws and the limiting menus are in the manuscript.
-/
noncomputable section
namespace PolicyPrices

def Safe (F A : ℝ) := ∀ p : ℝ, 0 < p → p < F → p ≤ A
theorem criterion {F A : ℝ} : Safe F A ↔ (0 < F → F ≤ A) := by
  constructor
  · intro h f
    by_contra! bad
    let p := (max 0 A + F)/2
    have m : max 0 A < F := max_lt f bad
    have a := le_max_left (0:ℝ) A
    have b := le_max_right (0:ℝ) A
    have := h p (by unfold p; linarith) (by unfold p; linarith)
    unfold p at this
    linarith
  · exact fun h _ x y => y.le.trans (h (x.trans y))

theorem sufficient {F A q extra top bot : ℝ}
    (h : F = q*A+(1-q+extra)*top-extra*bot)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (e : 0 ≤ extra) (tp : top ≤ 0) (bt : 0 ≤ bot) :
    Safe F A := by
  rw [criterion]
  intro f
  have l : F ≤ q*A := by
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-q+extra by linarith) tp,
      mul_nonneg e bt]
  have pos : 0 < A := by
    by_contra! n
    linarith only [l,f,mul_nonpos_of_nonneg_of_nonpos q0 n]
  linarith only [l,mul_le_mul_of_nonneg_right q1 pos.le]

/-- Each ordered pair gives the live score followed by the informed cost.
Ties are broken in favor of the lowest informed cost. -/
def Wins (M : Set (ℝ × ℝ)) (c : ℝ) :=
  ∃ v : ℝ, (v,c) ∈ M ∧ ∀ (w d : ℝ), (w,d) ∈ M → w < v ∨ (w = v ∧ c ≤ d)

def kept (Y t : ℝ) : Set (ℝ × ℝ) := {(0,0),(Y-t,t)}
def original (Y t X s : ℝ) (same : Bool) : Set (ℝ × ℝ) :=
  {(0,0),(Y-t,t),(2*Y,0),(X + if same then 2*Y else 0,s)}

/-- X = s(a·w−1), Y = t(b·w). Collinearity implies the two sign
conditions. The exchange gain is the first cost less the second cost. -/
theorem tail_swap {X Y s t : ℝ} {same : Bool}
    (sp : 0 < s) (tp : 0 < t)
    (sgn : 0 < X → (if same then 0 ≤ Y else Y ≤ 0)) :
    Wins (original Y t X s same) (if 0 < X then s else 0) ∧
    Wins (kept Y t) (if t < Y then t else 0) := by
  constructor
  · have high : Y-t < max 0 (2*Y) := by
      rcases le_total Y 0 with l|r
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    split
    next hx =>
      let k := X + if same then 2*Y else 0
      have hk : max 0 (2*Y) < k := by
        have z := sgn hx
        cases same <;> simp [k] at z ⊢ <;> constructor <;> linarith
      refine ⟨k,by simp [original,k],?_⟩
      intro w d hw
      simp only [original,Set.mem_insert_iff,Set.mem_singleton_iff, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ((le_max_left _ _).trans_lt hk)
      · exact Or.inl (high.trans hk)
      · exact Or.inl ((le_max_right _ _).trans_lt hk)
      · exact Or.inr ⟨rfl,le_rfl⟩
    next hx =>
      have maxMem : (max 0 (2*Y),0) ∈ original Y t X s same := by
        rcases le_total 0 (2*Y) with l|r
        · rw [max_eq_right l]; simp [original]
        · rw [max_eq_left r]; simp [original]
      have k : X + (if same then 2*Y else 0) ≤ max 0 (2*Y) := by
        have i := le_max_left (0:ℝ) (2*Y)
        have j := le_max_right (0:ℝ) (2*Y)
        split <;> linarith
      refine ⟨_,maxMem,?_⟩
      intro w d hw
      simp only [original,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hw
      have win (a b : ℝ) (h : a ≤ max 0 (2*Y)) (b0 : 0 ≤ b) :
          a < max 0 (2*Y) ∨ (a = max 0 (2*Y) ∧ 0 ≤ b) :=
        h.lt_or_eq.imp_right (fun e => ⟨e,b0⟩)
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact win _ _ (le_max_left _ _) le_rfl
      · exact Or.inl high
      · exact win _ _ (le_max_right _ _) le_rfl
      · exact win _ _ k sp.le
  · split
    next h =>
      refine ⟨Y-t,by simp [kept],?_⟩
      intro w d hw
      simp only [kept,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hw
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨rfl,le_rfl⟩
    next h =>
      refine ⟨0,by simp [kept],?_⟩
      intro w d hw
      simp only [kept,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hw
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,le_rfl⟩
      · rcases lt_or_eq_of_le (show Y-d ≤ 0 by linarith) with lt|eq
        · exact Or.inl lt
        · exact Or.inr ⟨eq,tp.le⟩

theorem proportional {x y a b : ℝ} (x0 : 0 < x) (y0 : 0 < y)
    (forward : ∀ s t : ℝ, 0 < s → 0 < t → Safe (s*a-t*b) (s*x-t*y))
    (back : ∀ s t : ℝ, 0 < s → 0 < t → Safe (s*b-t*a) (s*y-t*x)) :
    y*a = x*b := by
  have f := criterion.mp (forward y x y0 x0)
  have g := criterion.mp (back x y x0 y0)
  rcases lt_trichotomy (y*a) (x*b) with h|h|h
  · linarith only [h,g (by linarith)]
  · exact h
  · linarith only [h,f (by linarith)]

theorem third_offer {m l h p q D freq : ℝ} (event : m*(h-l)*freq = D-l*q) :
    D-p*q=m*(h-l)*freq+(l-p)*q := by linarith

#print axioms criterion
#print axioms sufficient
#print axioms tail_swap
#print axioms proportional
#print axioms third_offer

/-- Four ordered live rankings. f_i and g_i are the informed values on N
and M. If the sale is harmful, the restricted menu takes at least three
distinct values and two different removed items must be selected. -/
theorem five_intervals {f0 f1 f2 f3 g0 g1 g2 g3 : ℝ}
    (f : f2 ≤ f1)
    (g : g1 ≤ g0) (h : g3 ≤ g2)
    (best : f0 ≤ g0) (worst : g3 ≤ f3)
    (wants : 0 < 5*(f0-g0)+(f1-g1)+2*(f2-g2))
    (harm : 2*(f1-g1)+2*(f2-g2)+4*(f3-g3) <
       5*(f0-g0)+(f1-g1)+2*(f2-g2)) :
    f3 < f2 ∧ f1 < f0 ∧ f1 < g1 ∧ g2 < f2 ∧ g2 < g1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Count retained and removed items without requiring the informed values
of removed items to be different from every retained value. -/
theorem five_items {I : Type*} [DecidableEq I] {M N : Finset I}
    {a b c e f : I} (n : N ⊆ M)
    (an : a ∈ N) (bn : b ∈ N) (cn : c ∈ N)
    (em : e ∈ M) (fm : f ∈ M) (en : e ∉ N) (fn : f ∉ N)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ef : e ≠ f) : 5 ≤ M.card := by
  have ae : a ≠ e := fun i => en (i ▸ an)
  have af : a ≠ f := fun i => fn (i ▸ an)
  have be : b ≠ e := fun i => en (i ▸ bn)
  have bf : b ≠ f := fun i => fn (i ▸ bn)
  have ce : c ≠ e := fun i => en (i ▸ cn)
  have cf : c ≠ f := fun i => fn (i ▸ cn)
  let R : Finset I := {a,b,c,e,f}
  have size : R.card = 5 := by
    simp [R,ab,ac,bc,ef,ae,af,be,bf,ce,cf]
  have sub : R ⊆ M := by
    intro i hi
    simp [R] at hi
    rcases hi with h|h|h|h|h
    · exact h.symm ▸ n an
    · exact h.symm ▸ n bn
    · exact h.symm ▸ n cn
    · exact h.symm ▸ em
    · exact h.symm ▸ fm
  exact size ▸ Finset.card_le_card sub

#print axioms five_intervals
#print axioms five_items

end PolicyPrices

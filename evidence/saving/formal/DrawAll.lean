import DrawLong
import DrawFree

/-!
Order restricted rules by extension. A maximal one must cover all
wealths above the floor and can be chosen to preserve the initial
interval on which the balance falls to the floor.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Baseline

structure Prefix (P : Market) where
  D : Set ℝ
  start : P.a ∈ D
  above : D ⊆ Ici P.a
  init : ∀ k ∈ D, ∀ y ∈ Icc P.a k, y ∈ D
  next : ∀ k ∈ D, ∃ y ∈ D, k < y
  act : ℝ → ℝ
  val : ℝ → ℝ
  rule : P.Draw D act val

namespace Prefix
variable {P : Market} {g V : ℝ → ℝ} {t : ℝ}

def interval (h : P.Draw (Ico P.a t) g V) (ht : P.a < t) : Prefix P where
  D := Ico P.a t
  start := ⟨le_rfl,ht⟩
  above := Ico_subset_Ici_self
  init := fun _ hk _ hy => ⟨hy.1,hy.2.trans_lt hk.2⟩
  next := by
    intro k hk
    obtain ⟨y,hy,hy'⟩ := exists_between hk.2
    exact ⟨y,⟨hk.1.trans hy.le,hy'⟩,hy⟩
  act := g
  val := V
  rule := h

instance : Preorder (Prefix P) where
  le p q := p.D ⊆ q.D ∧ EqOn q.act p.act p.D ∧ EqOn q.val p.val p.D
  le_refl _ := ⟨Subset.rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,
    (k.2.1.mono h.1).trans h.2.1,(k.2.2.mono h.1).trans h.2.2⟩

theorem merge (S : Set (Prefix P)) (ch : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : BddAbove S := by
  let D := {k : ℝ | ∃ p ∈ S, k ∈ p.D}
  obtain ⟨q,hq⟩ := hne
  have pick (k : ℝ) : ∃ p ∈ S, k ∈ D → k ∈ p.D := by
    by_cases hk : k ∈ D
    · obtain ⟨p,hp,hk'⟩ := hk;exact ⟨p,hp,fun _ => hk'⟩
    exact ⟨q,hq,fun h => (hk h).elim⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice pick
  let j := fun k => (r k).act k
  let Z := fun k => (r k).val k
  have inc (p : Prefix P) (hp : p ∈ S) : p.D ⊆ D := fun _ hk => ⟨p,hp,hk⟩
  have same (p : Prefix P) (hp : p ∈ S) (k : ℝ) (hk : k ∈ p.D) :
      j k = p.act k ∧ Z k = p.val k := by
    have hj := (hr k).2 (inc p hp hk)
    rcases ch.total hp (hr k).1 with h|h
    · exact ⟨h.2.1 hk,h.2.2 hk⟩
    exact ⟨(h.2.1 hj).symm,(h.2.2 hj).symm⟩
  have sel (k : ℝ) (hk : k ∈ D) := (hr k).2 hk
  have above : D ⊆ Ici P.a := fun k hk => (r k).above (sel k hk)
  have go (k : ℝ) (hk : k ∈ D) : ∃ y ∈ D, k < y := by
    obtain ⟨y,hy,h⟩ := (r k).next k (sel k hk)
    exact ⟨y,inc _ (hr k).1 hy,h⟩
  have lo : ∀ k ∈ D, ∀ y ∈ Icc P.a k, y ∈ D :=
    fun k hk y hy => inc _ (hr k).1 ((r k).init k (sel k hk) y hy)
  have step (k : ℝ) (hk : k ∈ D) : Z (j k) = (r k).val (j k) :=
    (same (r k) (hr k).1 _ ((r k).rule.inside k (sel k hk))).2
  have law : P.Draw D j Z := by
    constructor
    · intro k hk
      exact inc _ (hr k).1 ((r k).rule.inside k (sel k hk))
    · intro k hk
      exact (r k).rule.down k (sel k hk)
    · intro k hk
      rw [step _ hk]
      exact (r k).rule.recu _ (sel _ hk)
    · intro k hk y hy hky
      have hy' := (r k).init k (sel k hk) y ⟨above hy,hky⟩
      rw [score,score,step _ hk,(same _ (hr k).1 _ hy').2]
      exact (r k).rule.optimal _ (sel k hk) _ hy' hky
    · intro k hk
      rw [score,step _ hk]
      exact (r k).rule.benchmark _ (sel _ hk)
    · intro k hk
      exact (r k).rule.bound _ (sel _ hk)
    · intro k hk
      have hs := sel _ hk
      obtain ⟨t,ht,hkt⟩ := (r k).next k hs
      refine ((r k).rule.right k hs).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hkt)] with y hy hy'
      have hy0 := (mem_Ici.mp (above hk)).trans (mem_Ioi.mp hy).le
      exact (same _ (hr k).1 _ ((r k).init _ ht y ⟨hy0,hy'.le⟩)).2.symm
  refine ⟨⟨D,inc q hq q.start,above,lo,go,j,Z,law⟩,?_⟩
  intro p hp
  exact ⟨inc _ hp,fun u hu => (same p hp u hu).1,fun u hu => (same p hp u hu).2⟩

lemma maximal (p : Prefix P) : ∃ q : Prefix P, p ≤ q ∧ IsMax q := by
  have ub : ∀ s ⊆ (univ : Set (Prefix P)), IsChain (· ≤ ·) s →
      ∀ y ∈ s, ∃ z ∈ (univ : Set (Prefix P)), ∀ j ∈ s, j ≤ z := by
    intro s _ hs y hy
    obtain ⟨z,hz⟩ := merge s hs ⟨y,hy⟩
    exact ⟨z,mem_univ _,fun j hj => hz hj⟩
  obtain ⟨q,hq,hmax⟩ := zorn_le_nonempty₀ univ ub p (mem_univ _)
  exact ⟨q,hq,fun _ h => hmax.2 (mem_univ _) h⟩

lemma domain (p : Prefix P) (hp : IsMax p) (low : P.η*P.B < 1-P.δ) :
    p.D = Ici P.a := by
  refine Subset.antisymm p.above ?_
  intro y hy
  by_contra hm
  have hb : BddAbove p.D := by
    refine ⟨y,?_⟩
    intro u hu
    exact le_of_not_gt (fun h => hm (p.init u hu y ⟨hy,h.le⟩))
  let t := sSup p.D
  have ne : p.D.Nonempty := ⟨P.a,p.start⟩
  have inside (k : ℝ) (hk : k ∈ p.D) : k < t := by
    obtain ⟨u,hu,hl⟩ := p.next k hk
    exact hl.trans_le (le_csSup hb hu)
  have ht := inside _ p.start
  have hd : p.D = Ico P.a t := by
    ext k
    constructor
    · intro hk;exact ⟨p.above hk,inside _ hk⟩
    intro hk
    obtain ⟨u,hu,hku⟩ := exists_lt_of_lt_csSup ne hk.2
    exact p.init _ hu _ ⟨hk.1,hku.le⟩
  have old := p.rule
  rw [hd] at old
  obtain ⟨u,hu,f,U,rule,eqg,eqv⟩ := prolong old ht low
  let q := interval rule (ht.trans hu)
  have cmp : p ≤ q := by
    refine ⟨?_,?_,?_⟩
    · intro k hk
      rw [hd] at hk
      exact ⟨hk.1,hk.2.trans hu⟩
    · exact fun _ hk => eqg (hd ▸ hk)
    · exact fun _ hk => eqv (hd ▸ hk)
  have here : t ∈ q.D := ⟨ht.le,hu⟩
  exact (lt_irrefl t) (inside _ ((hp cmp).1 here))

end Prefix
end Baseline
open Baseline

/-- A falling rule exists for every strictly positive floor at low
returns. It takes a nonempty initial interval to the floor. -/
theorem draw_positive {P : Market} (low : P.η*P.B < 1-P.δ) (pos : 0 < P.a) :
    ∃ g : ℝ → ℝ, P.Equilibrium g ∧ (∀ k, P.a ≤ k → g k ≤ k) ∧
      ∃ t : ℝ, P.a < t ∧ ∀ k ∈ Ico P.a t, g k = P.a := by
  obtain ⟨t,ht,seed⟩ := draw_seed low pos
  obtain ⟨q,hle,hmax⟩ := Prefix.maximal (Prefix.interval seed ht)
  have h := q.rule
  rw [Prefix.domain q hmax low] at h
  exact ⟨q.act,unrestrict low pos h,h.down,t,ht,fun _ hk => hle.2.1 hk⟩

#print axioms draw_positive
end GlobalStrictSaving.Market

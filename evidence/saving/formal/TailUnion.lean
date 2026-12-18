import TailClose
import Mathlib.Order.Zorn

/-!
Join a chain of extensions exactly where they agree. A single
member of the chain contains the state and any single proposed target,
so even unvisited alternatives remain subject to the incentive test.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Extension
variable {P : Market} {g V : ℝ → ℝ} {b : ℝ}

structure Segment (P : Market) where
  floor : ℝ
  nn : 0 ≤ floor
  act : ℝ → ℝ
  val : ℝ → ℝ
  law : P.TailLaw (Ioi floor) act val

namespace Segment

instance : Preorder (Segment P) where
  le p q := q.floor ≤ p.floor ∧ EqOn q.act p.act (Ioi p.floor) ∧ EqOn q.val p.val (Ioi p.floor)
  le_refl p := ⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  le_trans p q r h k :=
    ⟨k.1.trans h.1,(k.2.1.mono (Ioi_subset_Ioi h.1)).trans h.2.1,
      (k.2.2.mono (Ioi_subset_Ioi h.1)).trans h.2.2⟩

theorem join (S : Set (Segment P)) (ch : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : BddAbove S := by
  let b := sInf (floor '' S)
  have he := hne.image floor
  have hz : ∀ u ∈ floor '' S, 0 ≤ u := by rintro _ ⟨p,_,rfl⟩; exact p.nn
  have hb : 0 ≤ b := le_csInf he hz
  have bot (p : Segment P) (hp : p ∈ S) : b ≤ p.floor :=
    csInf_le ⟨0,hz⟩ ⟨p,hp,rfl⟩
  have pick (x : ℝ) : ∃ p ∈ S, b < x → p.floor < x := by
    by_cases hx : b < x
    · obtain ⟨_,⟨p,hp,rfl⟩,hy⟩ := exists_lt_of_csInf_lt he hx
      exact ⟨p,hp,fun _ => hy⟩
    obtain ⟨p,hp⟩ := hne
    exact ⟨p,hp,fun h => (hx h).elim⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice pick
  let j := fun t : ℝ => (r t).act t
  let Z := fun t : ℝ => (r t).val t
  have same (p : Segment P) (hp : p ∈ S) (k : ℝ) (hk : p.floor < k) :
      j k = p.act k ∧ Z k = p.val k := by
    have hq := (hr k).2 ((bot p hp).trans_lt hk)
    rcases ch.total hp (hr k).1 with h|h
    · exact ⟨h.2.1 hk,h.2.2 hk⟩
    exact ⟨(h.2.1 hq).symm,(h.2.2 hq).symm⟩
  have hs (k : ℝ) (hk : b < k) := (hr k).2 hk
  have law : P.TailLaw (Ioi b) j Z := by
    constructor
    · intro k hk
      exact (r k).law.rise _ (hs _ hk)
    · intro k hk
      exact (r k).law.budget _ (hs _ hk)
    · intro k hk
      have above := (hs k hk).trans ((r k).law.rise _ (hs k hk))
      have hv : Z (j k) = (r k).val (j k) := (same (r k) (hr k).1 _ above).2
      rw [hv]
      exact (r k).law.recu _ (hs _ hk)
    · intro k hk y hy hyk
      let p := r (min k y)
      have hp : p ∈ S := (hr _).1
      have hk' : p.floor < k := (hs _ (lt_min hk hy)).trans_le (min_le_left _ _)
      have hy' : p.floor < y := (hs _ (lt_min hk hy)).trans_le (min_le_right _ _)
      have act := (same p hp k hk').1
      have top := (same p hp (p.act k) (hk'.trans (p.law.rise _ hk'))).2
      rw [act,score,score,top,(same p hp y hy').2]
      exact p.law.optimal _ hk' _ hy' hyk
    · intro k hk
      exact (r k).law.bound _ (hs _ hk)
    · intro k hk
      have hi := hs k hk
      have hv := (r k).law.right _ hi
      refine hv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (same (r k) (hr k).1 t (hi.trans ht)).2.symm
  refine ⟨⟨b,hb,j,Z,law⟩,?_⟩
  intro p hp
  exact ⟨bot p hp,fun u hu => (same p hp u hu).1,fun u hu => (same p hp u hu).2⟩

theorem maximal (p : Segment P) : ∃ q : Segment P, p ≤ q ∧ IsMax q := by
  have ub : ∀ s ⊆ (univ : Set (Segment P)), IsChain (· ≤ ·) s →
      ∀ y ∈ s, ∃ z ∈ (univ : Set (Segment P)), ∀ j ∈ s, j ≤ z := by
    intro s _ hs y hy
    obtain ⟨z,hz⟩ := join s hs ⟨y,hy⟩
    exact ⟨z,mem_univ _,fun j hj => hz hj⟩
  obtain ⟨q,hq,hmax⟩ := zorn_le_nonempty₀ univ ub p (mem_univ _)
  exact ⟨q,hq,fun _ h => hmax.2 (mem_univ _) h⟩

theorem zero (q : Segment P) (hq : IsMax q) (spread : NoHoldBelowGrowth P) : q.floor = 0 := by
  rcases q.nn.eq_or_lt with h|h
  · exact h.symm
  obtain ⟨f,U,hfu,hf,hu⟩ := close q.law h spread
  obtain ⟨a,ha,lt,j,Z,law,hj,hz⟩ := down_step hfu h
  let r : Segment P := ⟨a,ha.le,j,Z,law⟩
  have le : q ≤ r :=
    ⟨lt.le,(hj.mono Ioi_subset_Ici_self).trans hf,(hz.mono Ioi_subset_Ici_self).trans hu⟩
  exact (lt.not_ge (hq le).1).elim

end Segment

/-- Preservation is literal, including the action at the old lower bound. -/
theorem extend (h : P.TailLaw (Ici b) g V) (hb : 0 < b) (spread : NoHoldBelowGrowth P) :
    ∃ j Z : ℝ → ℝ, P.TailLaw (Ioi 0) j Z ∧ EqOn j g (Ici b) ∧ EqOn Z V (Ici b) := by
  obtain ⟨a,ha,lt,f,U,hu,hf,hv⟩ := down_step h hb
  let p : Segment P := ⟨a,ha.le,f,U,hu⟩
  obtain ⟨q,le,mx⟩ := Segment.maximal p
  have hq := q.law
  rw [Segment.zero q mx spread] at hq
  have sub : Ici b ⊆ Ioi p.floor := fun _ hx => lt.trans_le hx
  exact ⟨q.act,q.val,hq,(le.2.1.mono sub).trans hf,(le.2.2.mono sub).trans hv⟩

#print axioms extend
end Extension
end GlobalStrictSaving.Market

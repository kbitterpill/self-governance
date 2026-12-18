import Bitrades
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.InformationTheory.Hamming

/-!
# Sharpness of the bitrade bound

This file proves that the length restriction is necessary, and checks the
permutation construction of Mogilnykh and Solov'eva for every q and r.
The final statements refer to the actual finite Hamming spaces.
-/
open Finset Function Equiv

namespace Bitrades
set_option linter.unusedSectionVars false

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]

lemma distance_eq (x y : ι → α) : dist x y = hammingDist x y := rfl

lemma Eigen.integer {S : Finset ι} {μ : ℚ} {f : (ι → α) → ℚ}
    (h : Eigen S μ f) (hf : f ≠ 0) :
    ∃ r : ℕ, μ = (Fintype.card α : ℚ)*r := by
  induction S using Finset.strongInductionOn generalizing μ f with
  | _ S ih =>
    by_cases hm : μ = 0
    · exact ⟨0,by simp [hm]⟩
    have nonz : ∃ i ∈ S, line i f ≠ 0 := by
      by_contra! ht
      obtain ⟨x,hx⟩ := ne_iff.mp hf
      have hh := h x
      have hz : ∑ i ∈ S, line i f x = 0 :=
        sum_eq_zero fun i hi => congrFun (ht i hi) x
      exact mul_ne_zero hm hx (hh.symm.trans hz)
    obtain ⟨i,hi,hm'⟩ := nonz
    obtain ⟨k,hk⟩ := ih _ (erase_ssubset hi) (h.next hi) hm'
    exact ⟨k+1,by push_cast; linarith⟩

theorem Perfect.length {P N : Finset (ι → α)} (h : Perfect P N) :
    ∃ r : ℕ, Fintype.card ι = Fintype.card α*r+1 := by
  obtain ⟨r,hr⟩ := h.eigen.integer h.nonzero
  refine ⟨r,?_⟩
  have he : (Fintype.card ι : ℚ) = Fintype.card α*(r:ℚ)+1 := by linarith
  exact_mod_cast he

theorem Perfect.equal_card {P N : Finset (ι → α)} (h : Perfect P N)
    (hq : 2 ≤ Fintype.card α) : P.card = N.card := by
  obtain ⟨r,hr⟩ := h.length
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hq' : (0:ℚ) < Fintype.card α := by
    exact_mod_cast (show 0 < Fintype.card α by omega)
  have hlt : (Fintype.card ι:ℚ)-1 < (r+1:ℚ)*Fintype.card α := by
    rw [hr]; push_cast; linarith
  have hs : r < (univ : Finset ι).card := by
    rw [card_univ,hr]
    have hl := Nat.mul_le_mul_right r hq
    omega
  have ht := (h.eigen.low r hlt).total hs
  have aux (T : Finset (ι → α)) : ∑ x, tag T x = (T.card : ℚ) := by
    simp [tag]
  simp only [signed,Pi.sub_apply,sum_sub_distrib,aux,sub_eq_zero] at ht
  exact_mod_cast ht

lemma near_one {x y : ι → α} (h : dist x y ≤ 1) {i : ι} (hi : x i ≠ y i)
    {j : ι} (hj : j ≠ i) : x j = y j := by
  by_contra hh
  exact hj (card_le_one.mp h j (by simp [hh]) i (by simp [hi]))

lemma near_of_outside {x y : ι → α} (i : ι)
    (h : ∀ j : ι, j ≠ i → x j = y j) : dist x y ≤ 1 :=
  line_near _ _ i ((on_line _ _ _).mpr fun j hj => by_contra fun ne => hj (h j ne))

lemma near_two {x y z : ι → α} (h : dist z x ≤ 1) (h' : dist z y ≤ 1)
    {i j : ι} (hij : i ≠ j) (hi : x i ≠ y i) (hj : x j ≠ y j)
    {k : ι} (hki : k ≠ i) (hkj : k ≠ j) : x k = y k := by
  by_cases hx : z i = x i
  · have he : z i ≠ y i := hx.symm ▸ hi
    have he' : z j ≠ x j := by
      intro e
      exact hj (e.symm.trans (near_one h' he hij.symm))
    exact (near_one h he' hkj).symm.trans (near_one h' he hki)
  · have he : z j ≠ y j := by
      intro e
      exact hj ((near_one h hx hij.symm).symm.trans e)
    exact (near_one h hx hki).symm.trans (near_one h' he hkj)

abbrev Blocks (β α : Type) := β → Perm α
abbrev Pos (β α : Type) := Option (β × α)

def parity (F : Blocks β α) : ℤˣ := ∏ k, Perm.sign (F k)

def word (u v : α) (F : Blocks β α) : Pos β α → α
  | none => if parity F = 1 then u else v
  | some (i,a) => F i a

def side (β : Type) [Fintype β] [DecidableEq β] (u v : α) :
    Finset (Pos β α → α) :=
  univ.image (word (β := β) u v)

def switched (F : Blocks β α) (i : β) (a b : α) : Blocks β α :=
  update F i (F i * swap a b)

section Construct
variable (u v : α) (F : Blocks β α) (i : β) {a b : α}

lemma parity_switched (hab : a ≠ b) :
    parity (switched F i a b) = -parity F := by
  unfold parity
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
    (fun k => Perm.sign (F k)) (mem_univ i)]
  have aux : (∏ k ∈ univ.erase i, Perm.sign (switched F i a b k)) =
      ∏ k ∈ univ.erase i, Perm.sign (F k) := by
    exact prod_congr rfl fun k hk => by simp [switched,(mem_erase.mp hk).1]
  rw [aux]
  simp [switched,Perm.sign_mul,Perm.sign_swap hab]

lemma minus_one_ne : (-1 : ℤˣ) ≠ 1 := by decide

lemma sw_marker (hab : a ≠ b) :
    word v u (switched F i a b) none = word u v F none := by
  rcases Int.units_eq_one_or (parity F) with he|he <;>
    simp [word, parity_switched F i hab,he, minus_one_ne]

lemma sw_marker_ne (huv : u ≠ v) (hab : a ≠ b) :
    word u v (switched F i a b) none ≠ word u v F none := by
  rcases Int.units_eq_one_or (parity F) with he|he <;>
    simp [word, parity_switched F i hab,he, minus_one_ne, huv,huv.symm]

lemma word_inj : Injective (word u v (β := β) (α := α)) := by
  intro F G H
  funext i
  exact Perm.ext fun a => congrFun H (some (i,a))

lemma side_card : (side β u v).card = (Fintype.card α).factorial ^ Fintype.card β := by
  rw [side,card_image_of_injective _ (word_inj u v),card_univ]
  simp [Blocks,Fintype.card_perm]

lemma sides_disjoint (huv : u ≠ v) : Disjoint (side β u v) (side β v u) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨q,_,e⟩ := mem_image.mp hy
  have hpq : p = q := by
    funext j
    exact Perm.ext fun a => (congrFun e (some (j,a))).symm
  subst q
  have := congrFun e none
  by_cases hz : parity p = 1 <;> simp [word,hz,huv,huv.symm] at this

lemma collision_swap {F G : Blocks β α} (hi : F i a ≠ G i a)
    (h : ∀ j c, (j,c) ≠ (i,a) → (j,c) ≠ (i,b) → F j c = G j c)
    (hb : F i b = G i a) : G = switched F i a b := by
  have aux : F i a = G i b := by
    obtain ⟨z,hz⟩ := (G i).surjective (F i a)
    by_cases hza : z = a
    · exact (hi (hza ▸ hz.symm)).elim
    by_cases hzb : z = b
    · simpa [hzb] using hz.symm
    have hFG := h i z (by simp [hza]) (by simp [hzb])
    exact (hza ((F i).injective (hFG.trans hz))).elim
  funext j
  apply Perm.ext
  intro z
  by_cases hj : j = i
  · subst j
    by_cases hza : z = a
    · subst z; simp [switched,hb]
    by_cases hzb : z = b
    · subst z; simp [switched,aux]
    have hFG := h i z (by simp [hza]) (by simp [hzb])
    simp [switched,swap_apply_of_ne_of_ne hza hzb,hFG]
  · simpa [switched,hj] using (h j z (by simp [hj]) (by simp [hj])).symm

lemma same_hit (huv : u ≠ v) {F G : Blocks β α} {z : Pos β α → α}
    (hf : dist z (word u v F) ≤ 1) (hg : dist z (word u v G) ≤ 1) : F = G := by
  by_contra hne
  obtain ⟨i,hi⟩ := ne_iff.mp hne
  obtain ⟨a,ha⟩ : ∃ a, F i a ≠ G i a := by
    by_contra! h
    exact hi (Perm.ext h)
  obtain ⟨b,hb⟩ := (F i).surjective (G i a)
  have hab : a ≠ b := by intro h; subst b; exact ha hb
  have hbb : F i b ≠ G i b := fun e => hab ((G i).injective (hb.symm.trans e))
  have hpair : (some (i,a) : Pos β α) ≠ some (i,b) := by simp [hab]
  have ha' : word u v F (some (i,a)) ≠ word u v G (some (i,a)) := ha
  have hb' : word u v F (some (i,b)) ≠ word u v G (some (i,b)) := hbb
  have outside (j : β) (c : α) (h1 : (j,c) ≠ (i,a)) (h2 : (j,c) ≠ (i,b)) :
      F j c = G j c :=
    near_two hf hg hpair ha' hb' (k := some (j,c))
      (fun h => h1 (Option.some.inj h)) (fun h => h2 (Option.some.inj h))
  have ee := near_two hf hg hpair ha' hb' (k := none) (by simp) (by simp)
  rw [collision_swap i ha outside hb] at ee
  exact sw_marker_ne u v F i huv hab ee.symm

lemma side_cap (huv : u ≠ v) (z : Pos β α → α) : hits (side β u v) z ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxm,hxd⟩ := mem_filter.mp hx
  obtain ⟨hym,hyd⟩ := mem_filter.mp hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hxm
  obtain ⟨q,_,rfl⟩ := mem_image.mp hym
  rw [same_hit u v huv hxd hyd]

/-- A hit at a word with unchanged permutation blocks is paired by the last
letter. A defect within one block is paired by exchanging two of its letters. -/
lemma partner {z : Pos β α → α} (hf : dist z (word u v F) ≤ 1) :
    ∃ G : Blocks β α, dist z (word v u G) ≤ 1 := by
  by_cases he : ∀ i a, z (some (i,a)) = F i a
  · refine ⟨F,near_of_outside none ?_⟩
    rintro (_|⟨j,c⟩) h
    · exact (h rfl).elim
    · exact he j c
  push Not at he
  obtain ⟨i,a,ha⟩ := he
  have unequal : z (some (i,a)) ≠ word u v F (some (i,a)) := ha
  obtain ⟨b,hb⟩ := (F i).surjective (z (some (i,a)))
  have hab : a ≠ b := by intro e; subst b; exact ha hb.symm
  refine ⟨switched F i a b,near_of_outside (some (i,b)) ?_⟩
  rintro (_|⟨j,c⟩) h
  · rw [sw_marker u v F i hab]
    exact near_one hf unequal (by simp)
  · by_cases hj : j = i
    · subst j
      by_cases hca : c = a
      · subst c
        simp [word,switched,hb]
      have hcb : c ≠ b := by simpa using h
      have hh := near_one hf unequal (j := some (i,c)) (by simp [hca])
      simpa [word,switched,swap_apply_of_ne_of_ne hca hcb] using hh
    · have hh := near_one hf unequal (j := some (j,c)) (by simp [hj])
      simpa [word,switched,hj] using hh

lemma side_positive (z : Pos β α → α) (h : 0 < hits (side β u v) z) :
    0 < hits (side β v u) z := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨hx,hnear⟩ := mem_filter.mp hx
  obtain ⟨F,_,rfl⟩ := mem_image.mp hx
  obtain ⟨G,hg⟩ := partner u v F hnear
  exact card_pos.mpr ⟨word v u G,mem_filter.mpr ⟨mem_image.mpr ⟨G,mem_univ _,rfl⟩,hg⟩⟩

theorem construction (huv : u ≠ v) : Perfect (side β u v) (side β v u) := by
  constructor
  · exact univ_nonempty.image _
  · exact univ_nonempty.image _
  · exact sides_disjoint _ _ huv
  · intro z
    have h₁ := side_cap _ _ huv z
    have h₂ := side_cap _ _ huv.symm z
    have h₃ := side_positive u v z
    have h₄ := side_positive v u z
    omega
  · exact side_cap _ _ huv

end Construct

section Rename
variable (e : ι ≃ β)

def move (x : ι → α) (j : β) := x (e.symm j)

lemma move_injective : Injective (move e (α := α)) := by
  intro x y h
  funext i
  simpa [move] using congrFun h (e i)

lemma move_distance (x : ι → α) (z : β → α) :
    dist z (move e x) = dist (z ∘ e) x := by
  unfold dist
  rw [card_filter,card_filter]
  simpa [move] using (e.sum_comp (fun j => if z j ≠ move e x j then (1:ℕ) else 0)).symm

lemma move_hits (P : Finset (ι → α)) (z : β → α) :
    hits (P.image (move e)) z = hits P (z ∘ e) := by
  rw [hits,filter_image,card_image_of_injective _ (move_injective e)]
  simp_rw [move_distance]
  rfl

theorem move_perfect {P N : Finset (ι → α)} (h : Perfect P N) :
    Perfect (P.image (move e)) (N.image (move e)) := by
  constructor
  · exact h.pos.image _
  · exact h.neg.image _
  · apply disjoint_left.mpr
    intro z hp hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hn
    exact disjoint_left.mp h.disjoint hx (move_injective e he ▸ hy)
  · intro z; rw [move_hits,move_hits,h.same]
  · intro z; rw [move_hits]; exact h.cap _

end Rename

/-- The construction exists on the conventional coordinate set Fin (q*r+1). -/
theorem attained (q r : ℕ) (hq : 2 ≤ q) :
    ∃ P N : Finset (Fin (q*r+1) → Fin q),
      Perfect P N ∧ P.card = q.factorial^r ∧ N.card = q.factorial^r := by
  let u : Fin q := ⟨0, by omega⟩
  let v : Fin q := ⟨1, by omega⟩
  have hne : u ≠ v := fun h => by
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    contradiction
  let e : Pos (Fin r) (Fin q) ≃ Fin (q*r+1) :=
    Fintype.equivOfCardEq (by simp [Pos,Fintype.card_option,Fintype.card_prod,Nat.mul_comm])
  refine ⟨_,_,move_perfect e (construction (β := Fin r) u v hne),?_,?_⟩ <;>
    rw [card_image_of_injective _ (move_injective e),side_card] <;> simp

/-- In H(qr+1,q) the least total size among all 1-perfect bitrades is
2(q!)^r. The empty family of bitrades is excluded by the existence clause. -/
theorem sharp (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    IsLeast {k : ℕ | ∃ P N : Finset (Fin (q*r+1) → Fin q),
      Perfect P N ∧ k = P.card + N.card} (2 * q.factorial^r) := by
  constructor
  · obtain ⟨P,N,h,hp,hn⟩ := attained q r hq
    exact ⟨P,N,h,by rw [hp,hn,two_mul]⟩
  · rintro k ⟨P,N,h,rfl⟩
    simpa using minimum_size P N h r hr (by simpa using hq) (by simp)

/-- The admissible lengths in the range of the survey question. -/
theorem length_iff (n q : ℕ) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (∃ P N : Finset (Fin n → Fin q), Perfect P N) ↔
      ∃ r : ℕ, 1 ≤ r ∧ n = q*r+1 := by
  constructor
  · rintro ⟨P,N,h⟩
    obtain ⟨r,he⟩ := h.length
    simp only [Fintype.card_fin] at he
    refine ⟨r,?_,he⟩
    by_contra! hz
    have er : r = 0 := by omega
    rw [er,mul_zero] at he
    omega
  · rintro ⟨r,_,rfl⟩
    obtain ⟨P,N,h,_⟩ := attained q r hq
    exact ⟨P,N,h⟩

end Bitrades

#print axioms Bitrades.sharp
#print axioms Bitrades.length_iff
#print axioms Bitrades.Perfect.equal_card

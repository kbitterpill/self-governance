import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sharp lower bound for the size of a 1-perfect bitrade

The final theorem is `Bitrades.minimum_size`. Its assumptions refer directly
to the two counts in each closed Hamming ball. No minimum-distance or spectral
hypothesis is required as input.
-/
open Finset Function

namespace Bitrades

set_option linter.unusedSectionVars false

@[simp] lemma rat_smul (r s : ℚ) : r • s = r * s := rfl

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Sum along a coordinate line, including the base point. -/
def line (i : ι) (f : (ι → α) → ℚ) (x : ι → α) : ℚ :=
  ∑ a : α, f (update x i a)

def dot (f g : (ι → α) → ℚ) : ℚ := ∑ x, f x * g x

def cut (i : ι) (D : Finset α) (f : (ι → α) → ℚ) (x : ι → α) : ℚ :=
  if x i ∈ D then f x else 0

def uses (i : ι) (D : Finset α) (f : (ι → α) → ℚ) : Prop :=
  ∀ x, x i ∉ D → f x = 0

section Algebra
variable (i j : ι) (D : Finset α) (f g : (ι → α) → ℚ)

lemma line_comm (hne : i ≠ j) : line i (line j f) = line j (line i f) := by
  funext x
  simp only [line, update_comm hne]
  exact sum_comm

lemma line_cut (hne : i ≠ j) : line i (cut j D f) = cut j D (line i f) := by
  funext x
  by_cases hx : x j ∈ D
  · simp [line, cut, hne.symm, hx]
  · simp [line, cut, hne.symm, hx]

lemma line_line : line i (line i f) = (Fintype.card α : ℚ) • line i f := by
  funext x
  simp [line, update_idem]

lemma line_sub : line i (f - g) = line i f - line i g := by
  funext x
  simp [line, sum_sub_distrib]

lemma line_smul (r : ℚ) : line i (r • f) = r • line i f := by
  funext x
  simp [line, mul_sum]

lemma dot_swap : dot f g = dot g f := by simp [dot, mul_comm]
lemma dot_nonneg : 0 ≤ dot f f := sum_nonneg fun _ _ => mul_self_nonneg _
lemma dot_positive (hf : f ≠ 0) : 0 < dot f f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨x, mem_univ _, mul_self_pos.mpr hx⟩

lemma dot_smul (r : ℚ) : dot f (r • g) = r * dot f g := by
  simp only [dot, Pi.smul_apply, rat_smul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma dot_sub (w : (ι → α) → ℚ) : dot f (g - w) = dot f g - dot f w := by
  simp [dot, mul_sub, sum_sub_distrib]

lemma dot_line : dot f (line i g) = dot (line i f) g := by
  let swap : ((ι → α) × α) → ((ι → α) × α) :=
    fun z => (update z.1 i z.2, z.1 i)
  have hi : Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap, update_idem]
  let e : ((ι → α) × α) ≃ ((ι → α) × α) := ⟨swap,swap,hi,hi⟩
  have h := e.sum_comp (fun z => f (update z.1 i z.2) * g z.1)
  have he (z : (ι → α) × α) : e z = (update z.1 i z.2, z.1 i) := rfl
  simpa [dot, line, mul_sum, sum_mul, Fintype.sum_prod_type, he, update_idem] using h

lemma line_psd : 0 ≤ dot f (line i f) := by
  by_cases h : Nonempty α
  · have hp : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
    have z := dot_nonneg (line i f)
    rw [← dot_line, line_line, dot_smul] at z
    exact nonneg_of_mul_nonneg_right z hp
  · have := not_nonempty_iff.mp h
    simp [dot, line]

lemma dot_cut (hu : uses i D f) : dot f (cut i D g) = dot f g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : x i ∈ D
  · simp [cut,hx]
  · simp [cut,hx,hu x hx]

lemma line_cut_line :
    line i (cut i D (line i f)) = (D.card : ℚ) • line i f := by
  funext x
  simp [line, cut, update_idem]

end Algebra

/-- Every sequence of r+1 sums along distinct active coordinates vanishes. -/
def Low : ℕ → Finset ι → ((ι → α) → ℚ) → Prop
  | 0, S, f => ∀ i ∈ S, line i f = 0
  | r+1, S, f => ∀ i ∈ S, Low r (S.erase i) (line i f)

section Restrict
variable {f g : (ι → α) → ℚ} {S U : Finset ι} {r : ℕ} {i : ι}

lemma Low.subset (h : Low r S f) (hs : U ⊆ S) : Low r U f := by
  induction r generalizing f S U with
  | zero => exact fun i hi => h i (hs hi)
  | succ r ih =>
    exact fun i hi => ih (h i (hs hi)) (erase_subset_erase _ hs)

lemma low_zero (r : ℕ) (S : Finset ι) : Low (α := α) r S 0 := by
  have lz (i : ι) : line (α := α) i 0 = 0 := by
    funext x
    simp [line]
  induction r generalizing S with
  | zero => exact fun i _ => lz i
  | succ r ih =>
    intro i _
    rw [lz]
    exact ih _

lemma Low.weaken (h : Low r S f) : Low (r+1) S f := by
  induction r generalizing f S with
  | zero =>
    intro i hi
    rw [h i hi]
    exact low_zero _ _
  | succ r ih => exact fun i hi => ih (h i hi)

lemma Low.sub (h : Low r S f) (k : Low r S g) : Low r S (f - g) := by
  induction r generalizing S f g with
  | zero =>
    intro i hi
    rw [line_sub, h i hi, k i hi, sub_zero]
  | succ r ih =>
    intro i hi
    rw [line_sub]
    exact ih (h i hi) (k i hi)

lemma Low.smul (h : Low r S f) (a : ℚ) : Low r S (a • f) := by
  induction r generalizing S f with
  | zero =>
    intro i hi
    rw [line_smul,h i hi]
    funext x
    simp
  | succ r ih =>
    intro i hi
    rw [line_smul]
    exact ih (h i hi)

lemma Low.restrict (h : Low r S f) (D : Finset α) (hi : i ∉ S) :
    Low r S (cut i D f) := by
  induction r generalizing S f with
  | zero =>
    intro j hj
    rw [line_cut _ _ _ _ (ne_of_mem_of_not_mem hj hi), h j hj]
    funext x
    simp [cut]
  | succ r ih =>
    intro j hj
    rw [line_cut _ _ _ _ (ne_of_mem_of_not_mem hj hi)]
    exact ih (h j hj) (fun ht => hi (mem_of_mem_erase ht))

end Restrict

/-- Sum of all active coordinate lines is μ times the array. -/
def Eigen (S : Finset ι) (μ : ℚ) (f : (ι → α) → ℚ) : Prop :=
  ∀ x, (∑ i ∈ S, line i f x) = μ * f x

section Spectrum
variable {S : Finset ι} {μ : ℚ} {f : (ι → α) → ℚ}

lemma Eigen.energy (h : Eigen S μ f) :
    (∑ i ∈ S, dot f (line i f)) = μ * dot f f := by
  unfold dot
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [← mul_sum, h x]
  ring

lemma Eigen.next (h : Eigen S μ f) {i : ι} (hi : i ∈ S) :
    Eigen (S.erase i) (μ - Fintype.card α) (line i f) := by
  intro x
  have hh : (∑ j ∈ S, line j (line i f) x) = μ * line i f x := by
    calc
      _ = ∑ j ∈ S, line i (line j f) x := by
        refine sum_congr rfl ?_
        intro j _
        by_cases hji : j = i
        · rw [hji]
        · rw [line_comm _ _ _ hji]
      _ = ∑ a : α, ∑ j ∈ S, line j f (update x i a) := sum_comm
      _ = _ := by
        rw [show line i f x = ∑ a : α, f (update x i a) from rfl, mul_sum]
        exact sum_congr rfl fun _ _ => h _
  rw [← sum_erase_add _ _ hi, line_line, Pi.smul_apply, rat_smul] at hh
  rw [sub_mul]
  exact eq_sub_of_add_eq hh

lemma Eigen.nonneg (h : Eigen S μ f) (hf : f ≠ 0) : 0 ≤ μ := by
  have hn : 0 ≤ μ * dot f f := by
    rw [← h.energy]
    exact sum_nonneg fun i _ => line_psd i f
  exact nonneg_of_mul_nonneg_left hn (dot_positive f hf)

lemma Eigen.low (h : Eigen S μ f) (r : ℕ)
    (hb : μ < (r+1 : ℚ) * Fintype.card α) : Low r S f := by
  induction r generalizing μ S f with
  | zero =>
    intro i hi
    by_contra hn
    have := (h.next hi).nonneg hn
    simp only [Nat.cast_zero,zero_add,one_mul] at hb
    linarith
  | succ r ih =>
    intro i hi
    apply ih (h.next hi)
    push_cast at hb
    linarith

end Spectrum

/-- At most Q letters are used in each active coordinate. -/
def Width (S : Finset ι) (Q : ℕ) (f : (ι → α) → ℚ) : Prop :=
  ∀ i ∈ S, ∃ D : Finset α, D.Nonempty ∧ D.card ≤ Q ∧ uses i D f

section Energy
variable {f g : (ι → α) → ℚ} {S : Finset ι} {Q r : ℕ} {i j : ι} {D : Finset α}

def proj (i : ι) (D : Finset α) (f : (ι → α) → ℚ) :=
  (D.card : ℚ)⁻¹ • cut i D (line i f)

lemma proj_fixed (hD : D.Nonempty) :
    line i (proj i D f) = line i f := by
  have hn : (D.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hD).ne'
  rw [proj,line_smul,line_cut_line]
  funext x
  simp only [Pi.smul_apply,rat_smul]
  field_simp

lemma uses.proj_sub (h : uses i D f) : uses i D (f - proj i D f) := by
  intro x hx
  simp [proj, cut, hx, h x hx]

lemma uses.line_other (h : uses i D f) (hne : i ≠ j) : uses i D (line j f) := by
  intro x hx
  exact sum_eq_zero fun a _ => h _ (by simpa [hne])

lemma proj_orth (h : uses i D g) (hz : line i g = 0) : dot g (proj i D f) = 0 := by
  rw [proj, dot_smul, dot_cut _ _ _ _ h, dot_line, hz]
  simp [dot]

lemma width_proj (h : Width (insert i S) Q f) (hi : i ∉ S) (D : Finset α) :
    Width S Q (proj i D f) ∧ Width S Q (f - proj i D f) := by
  have aux (j) (hj : j ∈ S) :
      ∃ E : Finset α, E.Nonempty ∧ E.card ≤ Q ∧ uses j E (proj i D f) ∧
        uses j E (f - proj i D f) := by
    obtain ⟨E,he,hc,hu⟩ := h j (mem_insert_of_mem hj)
    have hl := hu.line_other (ne_of_mem_of_not_mem hj hi)
    have hp : uses j E (proj i D f) := by
      intro x hx
      simp [proj,cut,hl x hx]
    exact ⟨E,he,hc,hp, fun x hx => by simp [hp x hx,hu x hx]⟩
  constructor
  · intro j hj
    obtain ⟨E,he,hc,hp,_⟩ := aux j hj
    exact ⟨E,he,hc,hp⟩
  · intro j hj
    obtain ⟨E,he,hc,_,hs⟩ := aux j hj
    exact ⟨E,he,hc,hs⟩

lemma dot_sub_left (x y z : (ι → α) → ℚ) :
    dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]

lemma dot_split (f p : (ι → α) → ℚ) (h : dot (f - p) p = 0) :
    dot f f = dot p p + dot (f - p) (f - p) := by
  rw [dot_sub (f - p),h,dot_sub_left,dot_swap p f]
  rw [dot_sub_left] at h
  linarith

lemma dot_line_split (f p : (ι → α) → ℚ) (j : ι)
    (h : dot (line j (f - p)) p = 0) :
    dot f (line j f) = dot p (line j p) + dot (f - p) (line j (f - p)) := by
  rw [dot_swap, line_sub, dot_sub] at h
  rw [line_sub,dot_sub (f-p),dot_sub_left,dot_sub_left,dot_line j f p,dot_swap (line j f) p]
  linarith

/-- A restricted array need not remain an eigenfunction. This bound needs
only its vanishing sums and the number of symbols used on each axis. -/
lemma spectral_upper (h : Low r S f) (hw : Width S Q f) :
    ∑ i ∈ S, dot f (line i f) ≤ (r : ℚ) * Q * dot f f := by
  induction S using Finset.induction_on generalizing f r with
  | empty =>
    rw [sum_empty]
    exact mul_nonneg (by positivity) (dot_nonneg _)
  | @insert i S hi ih =>
    cases r with
    | zero =>
      have hz : ∀ j ∈ insert i S, dot f (line j f) = 0 := by
        intro j hj
        rw [h j hj]
        simp [dot]
      rw [sum_eq_zero hz]
      simp
    | succ r =>
      obtain ⟨D,hD,hq,hu⟩ := hw i (mem_insert_self i S)
      let p := proj i D f
      have hp : Low r S p := by
        have hh : Low r S (line i f) := by
          simpa [erase_insert hi] using h i (mem_insert_self i S)
        exact (hh.restrict D hi).smul _
      have hg : Low (r+1) S (f-p) :=
        (h.subset (subset_insert _ _)).sub hp.weaken
      have hzg : line i (f-p) = 0 := by
        rw [line_sub, show line i p = line i f from proj_fixed hD, sub_self]
      have hug : uses i D (f-p) := hu.proj_sub
      have hgp : dot (f-p) p = 0 := proj_orth hug hzg
      have hiTerm : dot f (line i f) = (D.card : ℚ) * dot p p := by
        have hfp : dot f p = dot p p := by
          rw [dot_swap,dot_sub] at hgp
          rw [dot_swap]
          linarith
        have hdp : cut i D (line i f) = (D.card : ℚ) • p := by
          have hn : (D.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hD).ne'
          funext x
          simp only [p,proj,Pi.smul_apply,rat_smul]
          field_simp
        rw [← dot_cut i D f (line i f) hu, hdp, dot_smul, hfp]
      have hs : ∑ j ∈ S, dot f (line j f) =
          ∑ j ∈ S, dot p (line j p) + ∑ j ∈ S, dot (f-p) (line j (f-p)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        apply dot_line_split
        have hne := (ne_of_mem_of_not_mem hj hi).symm
        apply proj_orth (hug.line_other hne)
        rw [line_comm _ _ _ hne,hzg]
        funext x
        simp [line]
      obtain ⟨wp,wg⟩ := width_proj hw hi D
      have hdp : (D.card : ℚ) * dot p p ≤ Q * dot p p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (dot_nonneg p)
      rw [sum_insert hi,hiTerm,hs,dot_split f p hgp]
      have hp' := ih hp wp
      have hg' := ih hg wg
      push_cast at hg' ⊢
      linarith
end Energy

/-- The two inequalities inherited from the closed-ball condition.
One coordinate line can lose at most its full diagonal contribution. -/
structure Local (S : Finset ι) (f : (ι → α) → ℚ) : Prop where
  upper : ∀ i ∈ S, ∀ x, f x * line i f x ≤ f x * f x
  lower : ∀ x, ((S.card : ℚ)-1) * (f x * f x) ≤ ∑ i ∈ S, f x * line i f x

def supp (f : (ι → α) → ℚ) : Finset (ι → α) := univ.filter fun x => f x ≠ 0

def letters (f : (ι → α) → ℚ) (i : ι) := (supp f).image (fun x => x i)

section Slicing
variable {S : Finset ι} {f : (ι → α) → ℚ} {r : ℕ} {i : ι}

lemma Local.slice (h : Local S f) (hi : i ∈ S) (D : Finset α) :
    Local (S.erase i) (cut i D f) := by
  constructor
  · intro j hj x
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [line_cut _ _ _ _ hne]
    by_cases hx : x i ∈ D
    · simpa [cut,hx] using h.upper j hj x
    · simp [cut,hx]
  · intro x
    by_cases hx : x i ∈ D
    · have ht := h.lower x
      have hb : (S.erase i).card + 1 = S.card := by
        have hc := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
        rw [card_erase_of_mem hi]; omega
      rw [← sum_erase_add _ _ hi, ← hb, Nat.cast_add,Nat.cast_one] at ht
      have hsum : ∑ j ∈ S.erase i, cut i D f x * line j (cut i D f) x =
          ∑ j ∈ S.erase i, f x * line j f x := by
        apply sum_congr rfl
        intro j hj
        rw [line_cut _ _ _ _ (mem_erase.mp hj).1]
        simp [cut,hx]
      rw [hsum,show cut i D f x = f x by simp [cut,hx]]
      linarith [h.upper i hi x]
    · simp [cut,hx]

lemma Local.energy (h : Local S f) :
    ((S.card : ℚ) - 1) * dot f f ≤ ∑ i ∈ S, dot f (line i f) := by
  unfold dot
  rw [mul_sum,sum_comm (s := S)]
  exact sum_le_sum fun _ _ => h.lower _

lemma branching (h : Low r S f) (g : Local S f) (hf : f ≠ 0) (hr : r + 2 ≤ S.card) :
    ∃ i ∈ S, (S.card - 2) / r + 1 ≤ (letters f i).card := by
  let Q := (S.card - 2) / r
  by_contra! hn
  have hw : Width S Q f := by
    intro i hi
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
    have hm : ∀ y, f y ≠ 0 → y i ∈ letters f i := by
      intro y hy
      exact mem_image.mpr ⟨y,by simp [supp,hy],rfl⟩
    exact ⟨letters f i, ⟨x i,hm x hx⟩, Nat.lt_succ_iff.mp (hn i hi),
      fun y hy => by_contra (fun hne => hy (hm y hne))⟩
  have le := g.energy.trans (spectral_upper h hw)
  have hh := le_of_mul_le_mul_right le (dot_positive f hf)
  have hnq : r * Q + 2 ≤ S.card := by
    have k : r * Q ≤ S.card-2 := Nat.mul_div_le _ _
    omega
  have cast : (r : ℚ) * (Q : ℚ) + 2 ≤ S.card := by exact_mod_cast hnq
  linarith

lemma total_line (f : (ι → α) → ℚ) (i : ι) :
    ∑ x, line i f x = (Fintype.card α : ℚ) * ∑ x, f x := by
  have e := dot_line i (fun _ => 1) f
  simpa [dot,line,mul_sum] using e

lemma Low.total [Nonempty α] (h : Low r S f) (hs : r < S.card) : ∑ x, f x = 0 := by
  have hn : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  induction r generalizing S f with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hs
    have e := total_line f i
    rw [h i hi] at e
    exact (mul_eq_zero.mp (by simpa using e.symm)).resolve_left hn
  | succ r ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc : r < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
    have e := ih (h i hi) hc
    rw [total_line] at e
    exact (mul_eq_zero.mp e).resolve_left hn

lemma two_points (hf : f ≠ 0) (h : ∑ x, f x = 0) : 2 ≤ (supp f).card := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  change f x ≠ 0 at hx
  by_contra! hn
  have hu := card_le_one.mp (show (supp f).card ≤ 1 by omega)
  have ht : ∀ y ∈ (univ : Finset (ι → α)), y ≠ x → f y = 0 := by
    intro y _ hy
    by_contra ht
    exact hy (hu y (by simp [supp,ht]) x (by simp [supp,hx]))
  rw [sum_eq_single x ht (by simp)] at h
  exact hx h

/-- Main descent. We recompute the occupied alphabet of every child. -/
theorem array_lower [Nonempty α] (hr : 0 < r) (hs : r < S.card)
    (hf : f ≠ 0) (h : Low r S f) (g : Local S f) :
    2 * (∏ t ∈ range (S.card - 1), (t / r + 1)) ≤ (supp f).card := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases he : S.card = r+1
    · have hprod : (∏ t ∈ range (S.card - 1), (t / r + 1)) = 1 := by
        apply prod_eq_one
        intro t ht
        have ht' : t < r := by simpa [he] using mem_range.mp ht
        rw [Nat.div_eq_of_lt ht', zero_add]
      rw [hprod,mul_one]
      exact two_points hf (h.total hs)
    · obtain ⟨i,hi,hb⟩ := branching h g hf (by omega)
      have eq : (supp f).card =
          ∑ a ∈ letters f i, ((supp f).filter fun x => x i = a).card :=
        card_eq_sum_card_fiberwise (s := supp f) (t := letters f i) (f := fun x : ι → α => x i)
          (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)
      have why : S.card - 1 = (S.card - 2) + 1 := by omega
      rw [eq,why,prod_range_succ,←mul_assoc,mul_comm _ ( (S.card - 2) / r + 1)]
      refine (Nat.mul_le_mul_right _ hb).trans ?_
      have enum (N : ℕ) : (letters f i).card * N = ∑ _a ∈ letters f i, N := by
        simp
      rw [enum]
      refine sum_le_sum ?_
      intro a ha
      have hne : cut i {a} f ≠ 0 := by
        obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
        intro ez
        have e := congrFun ez x
        have ht : f x ≠ 0 := by simpa [supp] using hx
        simp [cut,hxa,ht] at e
      have hl := (h.subset (erase_subset i S)).restrict ({a} : Finset α)
        (notMem_erase i S)
      have hc : r < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
      have hz := ih _ (erase_ssubset hi) hc hne hl (g.slice hi _)
      have hu : supp (cut i {a} f) = ((supp f).filter fun x => x i = a) := by
        ext x
        by_cases hh : x i = a <;> simp [cut,supp,hh]
      rw [hu,card_erase_of_mem hi,Nat.sub_sub] at hz
      exact hz

end Slicing

/-- The Hamming distance counts positions that disagree. -/
def dist (x y : ι → α) := (univ.filter fun i => x i ≠ y i).card

/-- Number of members of T in the CLOSED radius-one ball at x. -/
def hits (T : Finset (ι → α)) (x : ι → α) := (T.filter fun y => dist x y ≤ 1).card

/-- Two nonempty, disjoint sets meeting every closed ball in matching
counts, each zero or one. -/
structure Perfect (P N : Finset (ι → α)) : Prop where
  pos : P.Nonempty
  neg : N.Nonempty
  disjoint : Disjoint P N
  same : ∀ x, hits P x = hits N x
  cap : ∀ x, hits P x ≤ 1

def tag (T : Finset (ι → α)) (x : ι → α) : ℚ := if x ∈ T then 1 else 0

def signed (P N : Finset (ι → α)) := tag P - tag N

section Geometry
variable (x y : ι → α) (T : Finset (ι → α)) (i : ι)

lemma on_line (x y : ι → α) (i : ι) :
    update x i (y i) = y ↔ ∀ j, x j ≠ y j → j = i := by
  constructor
  · intro e j hj
    by_contra hji
    apply hj
    simpa [hji] using congrFun e j
  · intro h
    funext j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji,show x j = y j from by_contra fun t => hji (h j t)]

lemma line_near (h : update x i (y i) = y) : dist x y ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  have hall := (on_line x y i).mp h
  exact (hall j (mem_filter.mp hj).2).trans (hall k (mem_filter.mp hk).2).symm

lemma directions :
    (∑ j : ι, if update x j (y j) = y then (1 : ℚ) else 0) =
    ((Fintype.card ι : ℚ)-1) * (if x=y then 1 else 0) +
      (if dist x y ≤ 1 then 1 else 0) := by
  by_cases he : x=y
  · subst y
    simp [dist]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  have hu (j : ι) (hj : j ≠ k) : update x j (y j) ≠ y :=
    fun h => hj ((on_line x y j).mp h k hk).symm
  have hr : update x k (y k) = y ↔ dist x y ≤ 1 := by
    refine ⟨line_near x y k,fun hh => (on_line x y k).mpr ?_⟩
    intro j hj
    exact card_le_one.mp hh j (by simp [hj]) k (by simp [hk])
  rw [sum_eq_single k (fun j _ hj => if_neg (hu j hj)) (by simp)]
  simp [he,hr]

lemma line_tag :
    line i (tag T) x = ∑ y ∈ T, if update x i (y i) = y then (1 : ℚ) else 0 := by
  have each (z : ι → α) : tag T z = ∑ y ∈ T, if z=y then (1 : ℚ) else 0 := by
    simp [tag]
  unfold line
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (z i)]
  · intro a _ ha
    exact if_neg (fun e => ha (by simpa using congrFun e i))
  · simp

lemma tag_ball :
    (hits T x : ℚ) = ∑ y ∈ T, if dist x y ≤ 1 then (1 : ℚ) else 0 := by
  simp [hits]

lemma line_bounds : 0 ≤ line i (tag T) x ∧ line i (tag T) x ≤ (hits T x : ℚ) := by
  rw [line_tag, tag_ball]
  constructor
  · exact sum_nonneg fun y _ => by split <;> norm_num
  · apply sum_le_sum
    intro z _
    by_cases h : update x i (z i) = z
    · simp [h,line_near _ _ _ h]
    · simp only [if_neg h]; split <;> norm_num

lemma sum_lines :
    (∑ j : ι, line j (tag T) x) =
    ((Fintype.card ι : ℚ)-1)*tag T x + hits T x := by
  simp_rw [line_tag]
  rw [sum_comm]
  simp_rw [directions]
  rw [sum_add_distrib, ← mul_sum, ← tag_ball]
  simp [tag]

end Geometry

section Bitrade
variable {P N : Finset (ι → α)}

lemma Perfect.eigen (h : Perfect P N) :
    Eigen univ ((Fintype.card ι : ℚ)-1) (signed P N) := by
  intro x
  simp_rw [signed,line_sub,Pi.sub_apply]
  rw [sum_sub_distrib,sum_lines,sum_lines,h.same x]
  ring

lemma Perfect.localBounds (h : Perfect P N) : Local univ (signed P N) := by
  constructor
  · intro i _ x
    obtain ⟨hp,hpp⟩ := line_bounds x P i
    obtain ⟨hn,hnn⟩ := line_bounds x N i
    have hc : (hits P x : ℚ) ≤ 1 := by exact_mod_cast h.cap x
    rw [←h.same x] at hnn
    rw [signed,line_sub,Pi.sub_apply,Pi.sub_apply]
    by_cases ex : x ∈ P <;> by_cases ey : x ∈ N <;>
      simp [tag, ex, ey] <;> linarith
  · intro x
    rw [← mul_sum, h.eigen x, card_univ]
    exact le_of_eq (by ring)

lemma Perfect.on_support (h : Perfect P N) : supp (signed P N) = P ∪ N := by
  ext x
  rw [supp,mem_filter,mem_union]
  have hd : x ∈ P → x ∉ N := fun hp => disjoint_left.mp h.disjoint hp
  by_cases hp : x ∈ P
  · simp [signed,tag,hp,hd hp]
  · by_cases hn : x ∈ N <;> simp [signed,tag,hp,hn]

lemma Perfect.nonzero (h : Perfect P N) : signed P N ≠ 0 := by
  obtain ⟨x,hx⟩ := h.pos
  intro e
  have hne := h.on_support
  have : x ∈ supp (signed P N) := hne.symm ▸ mem_union_left N hx
  simp [supp,e] at this

lemma staircase (q r : ℕ) (hr : 0 < r) :
    (∏ t ∈ range (q*r), (t / r + 1)) = q.factorial ^ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,prod_range_add,ih,Nat.factorial_succ,mul_pow]
    have hconst : (∏ k ∈ range r, ((q*r + k) / r + 1)) = (q+1)^r := by
      calc
        _ = ∏ _k ∈ range r, (q+1) := by
          refine prod_congr rfl ?_
          intro k hk
          rw [Nat.mul_comm q r,Nat.mul_add_div hr,Nat.div_eq_of_lt (mem_range.mp hk), add_zero]
        _ = _ := by simp
    rw [hconst,mul_comm]

/-- Sharp lower bound for the total size of a 1-perfect bitrade in H(qr+1,q). -/
theorem minimum_size (P N : Finset (ι → α)) (h : Perfect P N) (r : ℕ)
    (hr : 0 < r) (hq : 2 ≤ Fintype.card α)
    (hn : Fintype.card ι = Fintype.card α * r + 1) :
    2 * (Fintype.card α).factorial ^ r ≤ P.card + N.card := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have he : (Fintype.card ι : ℚ)-1 < (r+1 : ℚ) * Fintype.card α := by
    rw [hn]
    push_cast
    have hpos : (0:ℚ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
    linarith
  have hs : r < (univ : Finset ι).card := by
    rw [card_univ,hn]
    have ht : 2*r ≤ Fintype.card α*r := Nat.mul_le_mul_right r hq
    omega
  have hz := array_lower hr hs h.nonzero (h.eigen.low r he) h.localBounds
  rw [card_univ,hn,Nat.add_sub_cancel,staircase _ _ hr,h.on_support,card_union_of_disjoint h.disjoint] at hz
  exact hz

end Bitrade

end Bitrades

#print axioms Bitrades.minimum_size

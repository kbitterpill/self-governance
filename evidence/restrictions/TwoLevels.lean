import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open Set MeasureTheory

/-!
The finite-menu construction behind the alignment test in "When can buying a
restriction hurt?". D can be the vector space of finite signed lottery changes with
zero total mass. u is informed utility. v x is the live linear evaluation at
state x. A Level is a genuine finite list of equally good changes under u,
with its live maximum. The price statistic of a two-level menu is the mass
on which the higher list weakly wins.

This proof covers the max/min construction, compact separation, and passage
from an arbitrary strict upper-set deficit to a finite witness. It also proves
strict linear separation, the quantitative equivalence and the conversion
of any finite set of zero-sum shifts into ordinary lottery payoffs.
The application to continuous outcome utilities, upper-contour integration,
transport interpretation and dynamic sampling argument are in the paper.
-/
noncomputable section
namespace TwoLevels
variable {D X : Type*} [AddCommGroup D]
variable {u : D →+ ℝ} {v : X → D →+ ℝ}

/-- Maximal live score attained on a finite family of signed changes, all
with informed value r. -/
def Level (u : D →+ ℝ) (v : X → D →+ ℝ) (r : ℝ) (f : X → ℝ) : Prop :=
  ∃ S : Set D, S.Finite ∧ S.Nonempty ∧ (∀ z ∈ S, u z = r) ∧
    ∀ x, (∀ z ∈ S, v x z ≤ f x) ∧ (∃ z ∈ S, v x z = f x)

theorem single (z : D) : Level u v (u z) (fun x => v x z) := by
  refine ⟨{z}, finite_singleton _, singleton_nonempty _, ?_, ?_⟩
  · simp
  · intro x
    simp

theorem add_level {r s : ℝ} {f g : X → ℝ}
    (hf : Level u v r f) (hg : Level u v s g) :
    Level u v (r+s) (fun x => f x + g x) := by
  obtain ⟨A,fa,⟨a,ha⟩,ua,va⟩ := hf
  obtain ⟨B,fb,⟨b,hb⟩,ub,vb⟩ := hg
  refine ⟨image2 (· + ·) A B,fa.image2 _ fb,
    ⟨a+b,mem_image2.mpr ⟨a,ha,b,hb,rfl⟩⟩,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_image2.mp hz
    rw [map_add,ua i hi,ub j hj]
  · intro x
    constructor
    · intro z hz
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_image2.mp hz
      rw [map_add]
      exact add_le_add ((va x).1 i hi) ((vb x).1 j hj)
    · obtain ⟨i,hi,ei⟩ := (va x).2
      obtain ⟨j,hj,ej⟩ := (vb x).2
      exact ⟨i+j,mem_image2.mpr ⟨i,hi,j,hj,rfl⟩,by rw [map_add,ei,ej]⟩

theorem max_level {r : ℝ} {f g : X → ℝ}
    (hf : Level u v r f) (hg : Level u v r g) :
    Level u v r (fun x => max (f x) (g x)) := by
  obtain ⟨A,fa,⟨a,ha⟩,ua,va⟩ := hf
  obtain ⟨B,fb,_,ub,vb⟩ := hg
  refine ⟨A ∪ B,fa.union fb,⟨a, Or.inl ha⟩,?_,?_⟩
  · intro z hz
    exact hz.elim (ua z) (ub z)
  · intro x
    constructor
    · intro z hz
      rcases hz with i|j
      · exact ((va x).1 z i).trans (le_max_left _ _)
      · exact ((vb x).1 z j).trans (le_max_right _ _)
    · rcases le_total (f x) (g x) with h|h
      · obtain ⟨j,hj,ej⟩ := (vb x).2
        exact ⟨j,Or.inr hj,ej.trans (max_eq_right h).symm⟩
      · obtain ⟨i,hi,ei⟩ := (va x).2
        exact ⟨i,Or.inl hi,ei.trans (max_eq_left h).symm⟩

variable [TopologicalSpace X]

/-- Continuous difference of two finite maximum scores at levels one and zero. -/
def Test (u : D →+ ℝ) (v : X → D →+ ℝ) (f : X → ℝ) : Prop :=
  Continuous f ∧ ∃ h l : X → ℝ, Level u v 1 h ∧ Level u v 0 l ∧ ∀ x, f x = h x - l x

theorem elementary (cont : ∀ z, Continuous fun x => v x z) {z : D} (hz : u z = 1) :
    Test u v (fun x => v x z) := by
  refine ⟨cont z,fun x => v x z,fun x => v x 0,?_,?_,?_⟩
  · rw [← hz]
    exact single z
  · simpa only [map_zero] using (single (u:=u) (v:=v) (0:D))
  · simp

theorem maximum {f g : X → ℝ} (hf : Test u v f) (hg : Test u v g) :
    Test u v (fun x => max (f x) (g x)) := by
  obtain ⟨cf,h,l,H,L,e⟩ := hf
  obtain ⟨cg,j,k,J,K,d⟩ := hg
  have upper := max_level (add_level H K) (add_level J L)
  have lower := add_level L K
  simp only [add_zero] at upper lower
  refine ⟨cf.max cg,_,_,upper,lower,?_⟩
  intro x
  simp only [e,d]
  rcases le_total (h x - l x) (j x - k x) with a|a
  · rw [max_eq_right a, max_eq_right (show h x + k x ≤ j x + l x by linarith)]
    ring
  · rw [max_eq_left a, max_eq_left (show j x + l x ≤ h x + k x by linarith)]
    ring

theorem minimum {f g : X → ℝ} (hf : Test u v f) (hg : Test u v g) :
    Test u v (fun x => min (f x) (g x)) := by
  obtain ⟨cf,h,l,H,L,e⟩ := hf
  obtain ⟨cg,j,k,J,K,d⟩ := hg
  obtain ⟨z,hz⟩ : ∃ z, u z = 1 := by
    obtain ⟨_,_,⟨z,hz⟩,uz,_⟩ := H
    exact ⟨z,uz z hz⟩
  have shift := single (u:=u) (v:=v) (-z)
  rw [map_neg,hz] at shift
  have upper := add_level (add_level H J) shift
  have lower := add_level (max_level (add_level H K) (add_level J L)) shift
  norm_num at upper lower
  refine ⟨cf.min cg,_,_,upper,lower,?_⟩
  intro x
  simp only [e,d]
  rcases le_total (h x - l x) (j x - k x) with a|a
  · rw [min_eq_left a, max_eq_right (show h x + k x ≤ j x + l x by linarith)]
    ring
  · rw [min_eq_right a, max_eq_left (show j x + l x ≤ h x + k x by linarith)]
    ring

/-- Separation is required only across the two compact sets. -/
theorem separate_pair {K B : Set X} (kc : IsCompact K) (bc : IsCompact B)
    (kn : K.Nonempty) (bn : B.Nonempty) (cont : ∀ z, Continuous fun x => v x z)
    (sep : ∀ x ∈ K, ∀ y ∈ B, ∃ z, u z = 1 ∧ 0 < v x z ∧ v y z < 0) :
    ∃ f, Test u v f ∧ (∀ x ∈ K, 0 < f x) ∧ (∀ y ∈ B, f y < 0) := by
  classical
  have each (x : X) (hx : x ∈ K) :
      ∃ f, Test u v f ∧ 0 < f x ∧ ∀ y ∈ B, f y < 0 := by
    let I := {f : X → ℝ // Test u v f ∧ 0 < f x}
    have localTest (y : X) (hy : y ∈ B) : ∃ f : I, f.val y < 0 := by
      obtain ⟨z,uz,vx,vy⟩ := sep x hx y hy
      exact ⟨⟨fun p => v p z, elementary cont uz,vx⟩,vy⟩
    obtain ⟨y,hy⟩ := bn
    obtain ⟨base,_⟩ := localTest y hy
    let _ : Nonempty I := ⟨base⟩
    let U : I → Set X := fun i => {p | i.val p < 0}
    have cov : B ⊆ ⋃ i, U i := fun p hp => mem_iUnion.mpr (localTest p hp)
    have op (i : I) : IsOpen (U i) := isOpen_lt i.property.1.1 continuous_const
    have dir : Directed (· ⊆ ·) U := by
      intro i j
      refine ⟨⟨_,minimum i.property.1 j.property.1,
        lt_min i.property.2 j.property.2⟩,?_,?_⟩
      · intro p hp
        change i.val p < 0 at hp
        change min (i.val p) (j.val p) < 0
        exact lt_of_le_of_lt (min_le_left _ _) hp
      · intro p hp
        change j.val p < 0 at hp
        change min (i.val p) (j.val p) < 0
        exact lt_of_le_of_lt (min_le_right _ _) hp
    obtain ⟨i,hi⟩ := bc.elim_directed_cover U op cov dir
    exact ⟨i.val,i.property.1,i.property.2,fun _ hp => hi hp⟩
  let I := {f : X → ℝ // Test u v f ∧ ∀ y ∈ B, f y < 0}
  have localTest (x : X) (hx : x ∈ K) : ∃ f : I, 0 < f.val x := by
    obtain ⟨f,test,pos,neg⟩ := each x hx
    exact ⟨⟨f,test,neg⟩,pos⟩
  obtain ⟨x,hx⟩ := kn
  obtain ⟨base,_⟩ := localTest x hx
  let _ : Nonempty I := ⟨base⟩
  let U : I → Set X := fun i => {p | 0 < i.val p}
  have cov : K ⊆ ⋃ i, U i := fun p hp => mem_iUnion.mpr (localTest p hp)
  have op (i : I) : IsOpen (U i) := isOpen_lt continuous_const i.property.1.1
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨⟨_,maximum i.property.1 j.property.1,
      fun y hy => max_lt (i.property.2 y hy) (j.property.2 y hy)⟩,?_,?_⟩
    · intro p hp
      change 0 < i.val p at hp
      change 0 < max (i.val p) (j.val p)
      exact lt_of_lt_of_le hp (le_max_left _ _)
    · intro p hp
      change 0 < j.val p at hp
      change 0 < max (i.val p) (j.val p)
      exact lt_of_lt_of_le hp (le_max_right _ _)
  obtain ⟨i,hi⟩ := kc.elim_directed_cover U op cov dir
  exact ⟨i.val,i.property.1,fun _ hp => hi hp,i.property.2⟩

variable [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X]
variable {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.InnerRegularCompactLTTop] [ν.InnerRegularCompactLTTop]

omit [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop] in
private theorem inside {A : Set X} (hA : MeasurableSet A) {e : ℝ}
    (hp : 0 < e) (h : e < μ.real A) :
    ∃ K ⊆ A, IsCompact K ∧ K.Nonempty ∧ μ.real A - e < μ.real K := by
  obtain ⟨K,sub,k,g⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A)
    (ENNReal.ofReal_pos.mpr hp).ne'
  have d : μ.real (A \ K) < e :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp g
  rw [measureReal_sdiff sub k.measurableSet] at d
  refine ⟨K,sub,k,?_,by linarith⟩
  by_contra h0
  have empty : K = ∅ := not_nonempty_iff_eq_empty.mp h0
  rw [empty,measureReal_empty] at d
  linarith

/-- An upper event with probability deficit strictly greater than q has
a finite two-level signed-lottery test with normalized gap > q. -/
theorem finite_witness {A : Set X} (hA : MeasurableSet A) {q : ℝ}
    (q0 : 0 ≤ q) (gap : q < μ.real A - ν.real A)
    (cont : ∀ z, Continuous fun x => v x z)
    (sep : ∀ x ∈ A, ∀ y ∉ A, ∃ z, u z = 1 ∧ 0 < v x z ∧ v y z < 0) :
    ∃ f, Test u v f ∧ q < μ.real {x | 0 ≤ f x} - ν.real {x | 0 ≤ f x} := by
  let e := (μ.real A - ν.real A - q) / 3
  have ep : 0 < e := by unfold e; linarith
  have c1 := probReal_compl_eq_one_sub (μ:=μ) hA
  have c2 := probReal_compl_eq_one_sub (μ:=ν) hA
  have a0 : 0 ≤ ν.real A := measureReal_nonneg
  have a1 : 0 ≤ μ.real Aᶜ := measureReal_nonneg
  obtain ⟨K,ka,k,kn,kg⟩ := inside hA ep (show e < μ.real A by unfold e; linarith)
  obtain ⟨B,ba,b,bn,bg⟩ := inside hA.compl ep
      (show e < ν.real Aᶜ by unfold e; linarith)
  obtain ⟨f,test,above,below⟩ := separate_pair k b kn bn cont
    (fun x hx y hy => sep x (ka hx) y (ba hy))
  let R := {x | 0 ≤ f x}
  have hr : MeasurableSet R := (isClosed_le continuous_const test.1).measurableSet
  have kr : K ⊆ R := fun x hx => (above x hx).le
  have br : B ⊆ Rᶜ := fun x hx => not_le.mpr (below x hx)
  have k1 := measureReal_mono (μ:=μ) kr
  have b1 := measureReal_mono (μ:=ν) br
  rw [probReal_compl_eq_one_sub hr] at b1
  refine ⟨f,test,?_⟩
  change q < μ.real R - ν.real R
  unfold e at kg bg
  linarith

#print axioms minimum
#print axioms maximum
#print axioms separate_pair
#print axioms finite_witness


section Vectors
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- y is more aligned with u than x. Functions here act on zero-mass
differences, so positive affine copies act by positive multiplication. -/
def Aligned (u x y : E →ₗ[ℝ] ℝ) : Prop :=
  (∃ a : ℝ, a < 0 ∧ ∀ z, x z = a * u z) ∨
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ z, y z = a * u z + b * x z

private theorem line_flat {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hn
  have q := h ((-1-a)/b)
  rw [div_mul_cancel₀ _ hn] at q
  linarith

private theorem ray_bounds {a b : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ a+t*b) :
    0 ≤ a ∧ 0 ≤ b := by
  have hb : 0 ≤ b := by
    by_contra! hn
    have t : 0 < (1+|a|)/(-b) := div_pos (by positivity) (neg_pos.mpr hn)
    have k := h _ t
    have d : ((1+|a|)/(-b))*(-b) = 1+|a| := div_mul_cancel₀ _ (by linarith)
    linarith [le_abs_self a]
  refine ⟨?_,hb⟩
  by_contra! hn
  have t : 0 < (-a)/(b+1) := div_pos (neg_pos.mpr hn) (by linarith)
  have k := h _ t
  have d : ((-a)/(b+1))*(b+1) = -a := div_mul_cancel₀ _ (by linarith)
  linarith

/-- Strict separation, without any finite-dimensional assumption on E. -/
theorem strict_separator {u x y : E →ₗ[ℝ] ℝ} {e : E} (he : u e = 1)
    (hx : x ≠ 0) (bad : ¬ Aligned u x y) :
    ∃ z, u z = 1 ∧ 0 < x z ∧ y z < 0 := by
  by_contra miss
  have good (z : E) (hz : u z = 1) (xx : 0 < x z) : 0 ≤ y z :=
    le_of_not_gt fun yy => miss ⟨z,hz,xx,yy⟩
  apply bad
  by_cases different : ∃ d, u d = 0 ∧ x d ≠ 0
  · obtain ⟨d,ud,xd⟩ := different
    let r := (x d)⁻¹ • d
    have ur : u r = 0 := by simp [r,ud]
    have xr : x r = 1 := by simp [r,xd]
    let q := e - (x e) • r
    have uq : u q = 1 := by simp [q,ur,he]
    have xq : x q = 0 := by simp [q,xr]
    have bp : 0 ≤ y q ∧ 0 ≤ y r := by
      apply ray_bounds
      intro t ht
      have g := good (q + t • r) (by simp [uq,ur]) (by simpa [xq,xr] using ht)
      simpa using g
    have zero (z : E) (uz : u z = 0) (xz : x z = 0) : y z = 0 := by
      apply line_flat (a:=y (q+r))
      intro t
      have g := good (q+r+t • z) (by simp [uq,ur,uz]) (by simp [xq,xr,xz])
      simpa using g
    right
    refine ⟨y q,y r,bp.1,bp.2,?_⟩
    intro z
    have k := zero (z - u z • q - x z • r) (by simp [uq,ur]) (by simp [xq,xr])
    simp at k
    linarith
  · have ax (z : E) : x z = x e * u z := by
      have eq : x (z-u z • e) = 0 := by
        by_contra h
        exact different ⟨_,by simp [he],h⟩
      simp at eq
      linarith
    rcases lt_trichotomy (x e) 0 with h|h|h
    · exact Or.inl ⟨x e,h,ax⟩
    · apply False.elim
      apply hx
      ext z
      simpa [h] using ax z
    · right
      refine ⟨y e,0,good e he h,le_refl _,?_⟩
      intro z
      have k : y (z-u z • e) = 0 := by
        apply line_flat (a:=y e)
        intro t
        have q : u (e + t • (z - u z • e)) = 1 := by simp [he]
        have g := good _ q (by rw [ax _,q,mul_one]; exact h)
        simpa using g
      simp at k
      linarith

#print axioms strict_separator
end Vectors


section Deficit
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {a : E →ₗ[ℝ] ℝ} {b : X → E →ₗ[ℝ] ℝ}

def PriceTest (a : E →ₗ[ℝ] ℝ) (b : X → E →ₗ[ℝ] ℝ) :=
  Test a.toAddMonoidHom (fun x => (b x).toAddMonoidHom)

omit [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] in
theorem higher {x y : X} {f : X → ℝ} (h : PriceTest a b f)
    (xy : Aligned a (b x) (b y)) (win : 0 ≤ f x) : 0 ≤ f y := by
  obtain ⟨_,hi,lo,H,L,eq⟩ := h
  obtain ⟨_,_,_,levelH,maxH⟩ := H
  obtain ⟨_,_,_,levelL,maxL⟩ := L
  obtain ⟨i,im,ix⟩ := (maxH x).2
  have ui : a i = 1 := levelH i im
  change b x i = hi x at ix
  rw [eq] at win ⊢
  rcases xy with h|h
  · obtain ⟨s,neg,rule⟩ := h
    obtain ⟨j,jm,jx⟩ := (maxL x).2
    have uj : a j = 0 := levelL j jm
    change b x j = lo x at jx
    rw [rule,ui] at ix
    rw [rule,uj] at jx
    linarith
  · obtain ⟨s,t,hs,ht,rule⟩ := h
    obtain ⟨j,jm,jy⟩ := (maxL y).2
    have uj : a j = 0 := levelL j jm
    have jx : b x j ≤ lo x := (maxL x).1 j jm
    have iy : b y i ≤ hi y := (maxH y).1 i im
    change b y j = lo y at jy
    rw [rule,ui] at iy
    rw [rule,uj] at jy
    have k : b x j ≤ b x i := by linarith
    linarith only [iy,jy,hs,mul_le_mul_of_nonneg_left k ht]

/-- Quantitative two-level separation: a uniform q upper bound on the
normalized price gaps of every finite test is equivalent to that same
probability bound on every measurable upper event. -/
theorem quantitative_order {q : ℝ} (q0 : 0 ≤ q) {e : E} (norm : a e = 1)
    (nonconstant : ∀ x, b x ≠ 0)
    (cont : ∀ z, Continuous fun x => b x z) :
    (∀ f, PriceTest a b f →
      μ.real {x | 0 ≤ f x} - ν.real {x | 0 ≤ f x} ≤ q) ↔
      ∀ A : Set X, MeasurableSet A →
        (∀ x ∈ A, ∀ y, Aligned a (b x) (b y) → y ∈ A) →
          μ.real A - ν.real A ≤ q := by
  constructor
  · intro h A ha upper
    by_contra! gap
    obtain ⟨f,test,neg⟩ := finite_witness (u:=a.toAddMonoidHom)
      (v:=fun x => (b x).toAddMonoidHom) ha q0 gap cont
      (fun x hx y hy => strict_separator norm (nonconstant x) (fun k => hy (upper x hx y k)))
    exact (not_lt_of_ge (h f test)) neg
  · intro h f test
    have closed := isClosed_le (f:=fun _ : X => (0:ℝ)) continuous_const test.1
    exact h _ closed.measurableSet (fun x hx y hxy => higher test hxy hx)

#print axioms higher
#print axioms quantitative_order
end Deficit


section Lotteries
/-- Apply to the finite union of the supports of the shifts returned by
the two lists. Every row becomes a genuine probability vector. All utility
indices see a common positive scale and a row-independent additive offset. -/
theorem lottery_realization {I C : Type*} [Fintype I] [Fintype C] [Nonempty C]
    (d : I → C → ℝ) (zero : ∀ i, ∑ c, d i c = 0) :
    ∃ (p : I → C → ℝ) (M : ℝ) (cost : (C → ℝ) → ℝ), 0 < M ∧
      (∀ i c, 0 ≤ p i c) ∧ (∀ i, ∑ c, p i c = 1) ∧
      ∀ (u : C → ℝ) (i : I), M*(∑ c, (p i c)*(u c)) =
        cost u + ∑ c, (d i c)*(u c) := by
  classical
  let B := fun c => 1 + ∑ i, |d i c|
  let M := ∑ c, B c
  have pos (c : C) : 0 < B c := by
    have h := Finset.sum_nonneg (s:=Finset.univ)
      (fun (i:I) (_ : i ∈ Finset.univ) => abs_nonneg (d i c))
    unfold B
    linarith
  have mp : 0 < M := Finset.sum_pos (fun c _ => pos c) Finset.univ_nonempty
  let p := fun i c => (B c + d i c) / M
  refine ⟨p,M,fun u => ∑ c, B c * u c,mp,?_,?_,?_⟩
  · intro i c
    have low : |d i c| ≤ ∑ j, |d j c| :=
      Finset.single_le_sum (f:=fun j => |d j c|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact div_nonneg (by unfold B; linarith [neg_le_abs (d i c)]) mp.le
  · intro i
    unfold p
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul,Finset.sum_add_distrib,zero i,add_zero]
    exact mul_inv_cancel₀ mp.ne'
  · intro u i
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    unfold p
    rw [← mul_assoc,mul_div_cancel₀ _ mp.ne',add_mul]
#print axioms lottery_realization
end Lotteries

end TwoLevels

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
A finite upper bound on welfare. U,V denote utilities net of one half.
No continuity of the allocation, or equality of gains, is used.
Subscripts are arguments rather than indices for ease of transcription.
-/
open Finset Filter Topology
noncomputable section
namespace TwoMoves

/-- Moving mass on the second report dominates moving it in the first.
a,b are the first values on two labels. c,d are the SECOND values after
the move. Return valid fractions P,Q for the two opposite transfers. -/
theorem mix (a b c d h : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : c ≤ a) (hbd : d ≤ b) (hh : 0 < h)
    (pos : 0 < a+b) (order : b*(c+h) ≤ a*(d-h)) :
    ∃ P Q : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ Q ∧ Q ≤ 1 ∧
      (1-P)*a+Q*b = a+h ∧ P*a+(1-Q)*b=b-h ∧
      (1-P)*c+Q*d = c+h ∧ P*c+(1-Q)*d=d-h := by
  have hD : 0 < a*d-b*c := by nlinarith [mul_pos hh pos]
  refine ⟨h*(b-d)/(a*d-b*c),h*(a-c)/(a*d-b*c),
    div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hbd)) hD.le, ?_,
    div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hac)) hD.le, ?_, ?_, ?_, ?_, ?_⟩
  · apply (div_le_one hD).mpr
    nlinarith
  · apply (div_le_one hD).mpr
    nlinarith
  all_goals
    simp only [div_eq_mul_inv]
    linarith only [congrArg (fun t : ℝ => h*t) (mul_inv_cancel₀ hD.ne')]

/-- At nominal distance r move the first report by h. Split its high
label and redistribute the second one's stake until the pair mirrors.
The last coordinate is s-h. -/
theorem split (r h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (ht : r+2*h < 1) :
    let s := (1-r)/2
    let a := 1-s
    let t := a+h
    let L := h-s*h/t
    0 < s-h ∧ 0 < a ∧ 0 < L ∧ L ≤ h ∧
    s*a/t-L = s-h ∧ s*h/t+L=h ∧
    ∀ u v : ℝ, 0 ≤ u → 0 < v → u+v ≤ L →
      ∃ P Q : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ Q ∧ Q ≤ 1 ∧
      (1-P)*a+Q*h=a+v ∧ P*a+(1-Q)*h=h-v ∧
      (1-P)*(s*a/t-(u+v))+Q*(s*h/t+(u+v))=s*a/t-u ∧
      P*(s*a/t-(u+v))+(1-Q)*(s*h/t+(u+v))=s*h/t+u := by
  intro s a t L
  have hs : 0 < s-h := by unfold s; linarith
  have hsp : 0 < s := by linarith
  have ha : s < a := by unfold a s; linarith
  have hap : 0 < a := by linarith
  have hp : 0 < t := by unfold t; linarith
  have hL : 0 < L := by
    unfold L
    apply sub_pos.mpr
    apply (div_lt_iff₀ hp).mpr
    unfold t
    nlinarith
  have hU : L ≤ h := sub_le_self h (by positivity)
  have he : s*a/t-L = s-h := by
    unfold L
    field_simp
    unfold t
    ring
  refine ⟨hs,hap,hL,hU,he,by unfold L; ring,?_⟩
  intro u v hu hv huv
  have he' : s*h/t+L=h := by unfold L; ring
  have he'' : h*(s*a/t)=a*(s*h/t) := by ring
  have aux := mix a h (s*a/t-(u+v)) (s*h/t+(u+v)) v hap.le hh.le
    (by linarith) (by positivity) (by linarith) (by linarith) hv
    (by linarith) (by nlinarith)
  obtain ⟨P,Q,p0,p1,q0,q1,g1,g2,g3,g4⟩ := aux
  exact ⟨P,Q,p0,p1,q0,q1,g1,g2,by linarith,by linarith⟩

/-- On the path any change in the difference of gains is bounded by the
change of the two shares, plus errors in the IC and garbling tests. -/
theorem compare (k : ℕ) (h e η v r s : ℝ) (U V Z : ℕ → ℝ)
    (v0 : 0 ≤ v) (v1 : v ≤ h)
    (start1 : r ≤ U 0 + η) (start2 : V 0 ≤ s + η)
    (finish : U k = V k) (z0 : -1 ≤ Z 0) (zk : Z k ≤ 1)
    (ua : ∀ i < k, U i + v*Z i ≤ U (i+1)+e+η)
    (vb : ∀ i < k, V (i+1) ≤ V i + v*Z (i+1)+e) :
    r - s ≤ 2*h+((k:ℝ)+2)*η+2*k*e := by
  have point : ∀ i ∈ range k,
      (U i - V i + v * Z i) - (U (i+1) - V (i+1) + v*Z (i+1)) ≤ 2*e+η := by
    intro i hi
    linarith [ua i (mem_range.mp hi), vb i (mem_range.mp hi)]
  have agg := sum_le_sum point
  rw [sum_range_sub' (fun i => U i-V i+v*Z i), sum_const, card_range, nsmul_eq_mul] at agg
  linarith only [agg,start1,start2,finish,mul_le_mul_of_nonneg_left z0 v0,
    mul_le_mul_of_nonneg_left zk v0,v1]

def cost (h η e : ℝ) (k : ℕ) :=
  4*(h/k) + 2*((k:ℝ)+3)*η + (4*k+8)*e

/-- A longer interval, reached in two changes of report. -/
theorem pair (k : ℕ) (h η e d U V u v P Q z y : ℝ)
    (near : V ≤ U + η) (far : Q ≤ P + η)
    (pair1 : U+V=d*z)
    (first : U+h*z ≤ u+e) (back : u-h*y ≤ U+e)
    (second : v+h*y ≤ Q+e)
    (shift : u-v ≤ 2*(h/k)+((k:ℝ)+2)*η+2*k*e) :
    (d+4*h)*(U+V) ≤ d*(P+Q+cost h η e k) ∨ d < 0 := by
  by_cases hd : 0 ≤ d
  · left
    have t : U+V+4*h*z ≤ P+Q+cost h η e k := by
      unfold cost
      linarith
    linarith only [mul_le_mul_of_nonneg_left t hd,congrArg (fun a => 4*h*a) pair1]
  · exact Or.inr (lt_of_not_ge hd)

def dist (d h : ℝ) (j : ℕ) := d+2*j*h

/-- The complete finite telescoping step, with an allowed error per interval. -/
theorem chain (n : ℕ) (d h E : ℝ) (G : ℕ → ℝ)
    (hd : 0 < d) (hh : 0 < h) (he : 0 ≤ E)
    (edges : ∀ j < n, (dist d h j+4*h)*G j ≤ dist d h j*(G (j+1)+E))
    (last : G n ≤ dist d h n) :
    G 0 ≤ d*(d+2*h)/(dist d h n+2*h) + n*E := by
  have pos (j : ℕ) : 0 < dist d h j := by unfold dist; positivity
  have inc (j : ℕ) : dist d h (j+1) = dist d h j+2*h := by
    unfold dist
    push_cast
    ring
  let F (j : ℕ) := G j / (dist d h j * (dist d h j+2*h))
  have one : ∀ j ∈ range n, F j - F (j+1) ≤ E/(d*(d+2*h)) := by
    intro j hj
    have pj := pos j
    have hstep := edges j (mem_range.mp hj)
    have haux : d ≤ dist d h j := by unfold dist; simp; positivity
    have haux2 : d+2*h ≤ dist d h j+4*h := by linarith
    calc
      _ ≤ E/((dist d h j+2*h)*(dist d h j+4*h)) := by
        dsimp [F]
        rw [inc]
        have pp : 0 < dist d h j+2*h := by positivity
        have pp' : 0 < dist d h j+4*h := by positivity
        rw [show dist d h j+2*h+2*h=dist d h j+4*h by ring]
        field_simp
        linarith only [hstep]
      _ ≤ _ := div_le_div_of_nonneg_left he (by positivity)
        (mul_le_mul (by linarith : d ≤ dist d h j+2*h) haux2
          (by positivity) (by positivity))
  have allsteps := sum_le_sum one
  rw [sum_range_sub',sum_const,card_range,nsmul_eq_mul] at allsteps
  have bound : F n ≤ 1/(dist d h n+2*h) := by
    have hn := pos n
    dsimp [F]
    field_simp
    exact last
  have init : F 0 = G 0 / (d*(d+2*h)) := by simp [F,dist]
  rw [init] at allsteps
  have w : G 0/(d*(d+2*h)) ≤ 1/(dist d h n+2*h) + n*E/(d*(d+2*h)) := by
    rw [mul_div_assoc]
    linarith only [allsteps,bound]
  apply le_trans ((div_le_iff₀ (by positivity : 0 < d*(d+2*h))).mp w)
  have pn := pos n
  apply le_of_eq
  field_simp

theorem exact_ratio (A : ℝ) (w : A*(1+(Real.sqrt 2-1)) ≤ 1+(Real.sqrt 2-1)^2) :
    A ≤ 2*(Real.sqrt 2-1) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt 2)
  nlinarith

#print axioms TwoMoves.split
#print axioms TwoMoves.compare
#print axioms TwoMoves.pair
#print axioms TwoMoves.chain
#print axioms TwoMoves.exact_ratio
end TwoMoves

namespace TwoMoves

/-- Entries directly read off the two neighboring symmetric test cases and
their intermediate case. The path has k small transfers. -/
structure Interval (k : ℕ) (d h η e G H : ℝ) where
  U : ℝ
  V : ℝ
  u : ℝ
  v : ℝ
  P : ℝ
  Q : ℝ
  z : ℝ
  y : ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  Z : ℕ → ℝ
  stepSize : ℝ
  stepNonneg : 0 ≤ stepSize
  stepBound : stepSize ≤ h/k
  beginA : u ≤ A 0 + η
  beginB : B 0 ≤ v + η
  finish : A k = B k
  z0 : -1 ≤ Z 0
  zk : Z k ≤ 1
  firstAlong : ∀ i < k, A i + stepSize*Z i ≤ A (i+1)+e+η
  secondAlong : ∀ i < k, B (i+1) ≤ B i + stepSize*Z (i+1)+e
  near : V ≤ U + η
  far : Q ≤ P + η
  gain1 : U+V=G
  gain2 : P+Q=H
  identity : U+V=d*z
  first : U+h*z ≤ u+e
  back : u-h*y ≤ U+e
  second : v+h*y ≤ Q+e

theorem finite_bound (n k : ℕ) (d h η e : ℝ) (G : ℕ → ℝ)
    (hd : 0 < d) (hh : 0 < h) (he : 0 ≤ e) (hη : 0 ≤ η)
    (finish : dist d h n+2*h=1) (last : G n ≤ dist d h n)
    (tests : ∀ j < n, Interval k (dist d h j) h η e (G j) (G (j+1))) :
    G 0 ≤ d*(d+2*h) + n * cost h η e k := by
  have ev : 0 ≤ cost h η e k := by unfold cost; positivity
  have edges (j : ℕ) (hj : j < n) :
      (dist d h j+4*h)*G j ≤ dist d h j*(G (j+1)+cost h η e k) := by
    let t := tests j hj
    have hs := compare k (h/k) e η t.stepSize t.u t.v t.A t.B t.Z
      t.stepNonneg t.stepBound t.beginA t.beginB t.finish t.z0 t.zk
      t.firstAlong t.secondAlong
    have dj : 0 ≤ dist d h j := by unfold dist; positivity
    have w := (pair k h η e (dist d h j) t.U t.V t.u t.v t.P t.Q t.z t.y t.near
      t.far t.identity t.first t.back t.second hs).resolve_right (not_lt.mpr dj)
    rw [t.gain1,t.gain2] at w
    exact w
  simpa only [finish,div_one] using chain n d h (cost h η e k) G hd hh ev edges last

/-- If every tolerance at every mesh is possible at the same welfare
guarantee, that guarantee on this distance cannot exceed d². -/
theorem uniform (d R : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (test : ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → dist d h n+2*h=1 →
       ∀ η : ℝ, 0 < η → ∃ G : ℕ → ℝ, R ≤ G 0 ∧ G n ≤ dist d h n ∧
          (∀ j < n, Nonempty (Interval n (dist d h j) h η η (G j) (G (j+1))))) :
    R ≤ d^2 := by
  by_contra! lt
  let gap := R-d^2
  have hp : 0 < gap := by unfold gap; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (8/gap)
  have npos : (0:ℝ) < n := lt_trans (by positivity) hn
  have big : 8 < (n:ℝ)*gap := (div_lt_iff₀ hp).mp hn
  have npos' : 0 < n := by exact_mod_cast npos
  let h := (1-d)/(2*((n:ℝ)+1))
  have hh : 0 < h := div_pos (by linarith) (by positivity)
  have endp : dist d h n+2*h=1 := by
    unfold dist h
    field_simp
    ring
  have hl : (n:ℝ)*h < 1/2 := by unfold dist at endp; linarith
  let C := 2*((n:ℝ)+3)+(4*n+8)
  have cp : 0 < C := by unfold C; positivity
  let η := gap/(2*n*C)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨G,g0,gl,I⟩ := test n npos' h hh endp η he
  have upper := finite_bound n n d h η η G hd hh he.le he.le endp gl
    (fun j hj => Classical.choice (I j hj))
  have ce : (n:ℝ)*cost h η η n = 4*h + gap/2 := by
    have hv : η*(2*n*C)=gap := div_mul_cancel₀ _ (by positivity)
    have hv' : h/(n:ℝ)*n=h := div_mul_cancel₀ _ npos.ne'
    unfold cost
    unfold C at hv
    linarith only [hv,hv']
  rw [ce] at upper
  have eq : gap=R-d^2 := rfl
  have e2 : 4*h + 2*d*h < gap/2 := by
    have e3 : 12*h < gap := by
      apply lt_of_mul_lt_mul_left _ npos.le
      nlinarith [mul_pos npos hp]
    nlinarith
  linarith only [eq,e2,upper,g0]

#print axioms TwoMoves.finite_bound
#print axioms TwoMoves.uniform
end TwoMoves

import GeneralEmbed

/-!
# Policies with measurable decisions after every history

A policy is indexed by the remaining offers, open slots and length
of the observed history. A decision can use every past label, the
new label, and the preceding accept/decline branches. Its two
continuations are independent choices of subtrees. Values on each
sample average out the behavioral randomization only.
-/

open MeasureTheory Finset
noncomputable section
namespace Selection.General

universe u

inductive Policy (Ω : Type u) [MeasurableSpace Ω] : ℕ → ℕ → ℕ → Type u
  | done {k t} : Policy Ω 0 k t
  | full {n t} : Policy Ω (n+1) 0 t
  | decide {n k t} (q : (Fin t → Ω) × Ω → ℝ)
      (meas : Measurable q) (prob : ∀ w, q w ∈ Set.Icc (0:ℝ) 1)
      (skip : Policy Ω n (k+1) (t+1)) (take : Policy Ω n k (t+1)) :
      Policy Ω (n+1) (k+1) t

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Head and tail of a finite sequence as a measurable equivalence. -/
def peel (n : ℕ) : (Fin (n+1) → Ω) ≃ᵐ (Ω × (Fin n → Ω)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0

theorem peel_apply {n : ℕ} (w : Fin (n+1) → Ω) :
    peel n w = (w 0,fun i => w i.succ) := by
  rw [peel,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply]
  simp
  funext i
  rfl

theorem peel_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (peel n) (iid μ (n+1)) (μ.prod (iid μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0

/-- Histories are stored with the most recent observation first. -/
def extend {t : ℕ} (h : Fin t → Ω) (x : Ω) := (peel t).symm (x,h)

namespace Policy
variable {n k t : ℕ}

def gain (X : Ω → ℝ) : {n k t : ℕ} → Policy Ω n k t → (Fin t → Ω) → (Fin n → Ω) → ℝ
  | _,_,_, .done,_,_ => 0
  | _,_,_, .full,_,_ => 0
  | _+1,_,_,.decide q _ _ skip take,h,w =>
    let x := (peel _ w).1
    let rest := (peel _ w).2
    (1-q (h,x)) * gain X skip (extend h x) rest +
       q (h,x) * (X x + gain X take (extend h x) rest)

theorem joint_measurable (P : Policy Ω n k t) {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (fun z : (Fin t → Ω) × (Fin n → Ω) => P.gain X z.1 z.2) := by
  induction P with
  | done => simp only [gain]; exact measurable_const
  | full => simp only [gain]; exact measurable_const
  | @decide n k t q hq _ skip take hs ht =>
    let split := fun z : (Fin t → Ω) × (Fin (n+1) → Ω) => peel n z.2
    have hw : Measurable split := (peel n).measurable.comp measurable_snd
    have hp := hq.comp (measurable_fst.prodMk hw.fst)
    have hh := (peel t).symm.measurable.comp (hw.fst.prodMk measurable_fst)
    have htail := hh.prodMk hw.snd
    exact ((measurable_const.sub hp).mul (hs.comp htail)).add
      (hp.mul ((hX.comp hw.fst).add (ht.comp htail)))

theorem gain_measurable (P : Policy Ω n k t) {X : Ω → ℝ} (hX : Measurable X)
    (h : Fin t → Ω) : Measurable (P.gain X h) :=
  (P.joint_measurable hX).comp ((measurable_const (a := h)).prodMk measurable_id')

theorem gain_congr (P : Policy Ω n k t) (h : Fin t → Ω) {w : Fin n → Ω}
    {X Y : Ω → ℝ} (he : ∀ i, X (w i) = Y (w i)) :
    P.gain X h w = P.gain Y h w := by
  induction P with
  | done => rfl
  | full => rfl
  | @decide n k t q _ _ skip take hs ht =>
    simp only [gain,peel_apply]
    have hh : ∀ i : Fin n, X (w i.succ) = Y (w i.succ) := fun i => he _
    rw [he 0,hs (extend h (w 0)) hh,ht (extend h (w 0)) hh]

private theorem convex_abs {q a b c z : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ z) (hb : |b| ≤ z) :
    |(1-q)*a+q*(c+b)| ≤ |c|+z := by
  have hp := sub_nonneg.mpr hq.2
  have ht : |c+b| ≤ |c|+z := (abs_add_le _ _).trans (add_le_add_right hb _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq.1]
  have hh : |a| ≤ |c|+z := ha.trans (le_add_of_nonneg_left (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hh hp,mul_le_mul_of_nonneg_left ht hq.1]

theorem gain_bound (P : Policy Ω n k t) (X : Ω → ℝ) (h : Fin t → Ω) (w : Fin n → Ω) :
    |P.gain X h w| ≤ ∑ i, |X (w i)| := by
  induction P with
  | done => simp [gain]
  | full =>
    rw [gain,abs_zero]
    exact sum_nonneg (fun _ _ => abs_nonneg _)
  | @decide n k t q _ hq skip take hs ht =>
    simp only [gain,peel_apply]
    rw [Fin.sum_univ_succ]
    exact convex_abs (hq _) (hs (extend h (w 0)) (fun i => w i.succ))
      (ht (extend h (w 0)) (fun i => w i.succ))

end Policy
end Selection.General

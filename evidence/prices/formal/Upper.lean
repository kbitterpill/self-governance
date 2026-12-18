import Renewal
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PriceGrid
set_option maxHeartbeats 650000

def Good (θ : ℝ → ℝ) : Prop :=
  AntitoneOn θ (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1, θ x ∈ Icc (0:ℝ) 1

def Plan (q : ℕ) (Y : ℕ → ℝ) : Prop :=
  Y 0 = 0 ∧ (∀ i ≤ q, Y i ∈ Icc (0:ℝ) 1) ∧ ∀ i < q, Y i ≤ Y (i+1)

def score (q : ℕ) (θ : ℝ → ℝ) (Y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range q, θ (Y (i+1)) * (Y (i+1) - Y i)

def worst (q : ℕ) (θ : ℝ → ℝ) : ℝ :=
  sSup {s | ∃ Y, Plan q Y ∧ s = score q θ Y}

def Y (q : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => f q (i+t)

lemma rankAux {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (i:ℝ)+t ∈ Icc 0 (q:ℝ) := by
  have hn : (i:ℝ)+1 ≤ q := by exact_mod_cast hi
  exact ⟨add_nonneg (by positivity) ht.1, by linarith [ht.2]⟩

lemma planY (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Plan q (Y q t) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨le_rfl,zero_le_one⟩
    | succ j =>
      have hu := rankAux (i:=j) hi ht
      exact ⟨(fpos hu).le, f_le_one hu.2⟩
  intro i hi
  cases i with
  | zero => exact (fpos (rankAux hi ht)).le
  | succ j =>
    change f q (j+t) ≤ f q (↑(j+1:ℕ)+t)
    exact (strict_f q).monotoneOn (rankAux (by omega : j < q) ht) (rankAux hi ht)
      (by push_cast; linarith)

lemma shiftCont {q i : ℕ} (hi : i ≤ q) : ContinuousOn (fun t => Y q t i) (Icc 0 1) := by
  cases i with
  | zero => exact continuousOn_const
  | succ i =>
    exact (contf q).comp (continuous_const.add continuous_id').continuousOn
      (fun x hx => (rankAux (i:=i) hi hx).1)

lemma shiftDeriv {q i : ℕ} (hi : i < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => Y q z (i+1)) (Y q t (i+1) - Y q t i) t := by
  have hn : (i:ℝ)+1 ≤ q := by exact_mod_cast hi
  have h : (i:ℝ)+t ∈ Ioo 0 (q:ℝ) := by
    exact ⟨add_pos_of_nonneg_of_pos (by positivity) ht.1,by linarith [ht.2]⟩
  have hj : (i:ℝ)+t ≠ 1 := by
    rcases Nat.eq_zero_or_pos i with rfl|hpos
    · simp; linarith [ht.2]
    have : (1:ℝ) ≤ i := by exact_mod_cast hpos
    linarith [ht.1]
  have r := (deriv_f h hj).comp t ((hasDerivAt_id' t).const_add (i:ℝ))
  have b : Y q t i = f q (i+t-1) := by
    cases i with
    | zero => exact (fneg q (by simp;linarith [ht.2])).symm
    | succ i =>
       rw [Y, Nat.cast_add, Nat.cast_one]
       congr 1
       ring
  rw [b]
  simp only [mul_one] at r
  exact r

lemma intY {q i : ℕ} (hi : i < q) {θ : ℝ → ℝ} (h : Good θ) :
    IntervalIntegrable (fun t => θ (Y q t (i+1)) * (Y q t (i+1)-Y q t i)) volume 0 1 := by
  have ant : AntitoneOn (fun t => θ (Y q t (i+1))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx y hy hxy
    apply h.1 ((planY q hx).2.1 _ hi) ((planY q hy).2.1 _ hi)
    exact (strict_f q).monotoneOn (rankAux hi hx) (rankAux hi hy)
      (add_le_add_right hxy _)
  apply ant.intervalIntegrable.mul_continuousOn
  rw [uIcc_of_le zero_le_one]
  exact (shiftCont hi).sub (shiftCont hi.le)


lemma int_shift_score (q : ℕ) {θ : ℝ → ℝ} (h : Good θ) :
    (∫ t in (0:ℝ)..1, score q θ (Y q t)) = ∫ x in (R q)..1, θ x := by
  have hv (j : ℕ) (hj : j ≤ q) : f q j ∈ Icc (0:ℝ) 1 :=
    ⟨nonneg_f q (by exact_mod_cast hj), f_le_one (by exact_mod_cast hj)⟩
  have int (i : ℕ) (hi : i < q) :
      IntervalIntegrable θ volume (f q i) (f q ↑(i+1:ℕ)) := by
    have h1 := hv i hi.le
    have h2 := hv _ hi
    have hk : f q i ≤ f q ↑(i+1:ℕ) := mono_f
      (show (i:ℝ) ≤ q by exact_mod_cast hi.le)
      (show (↑(i+1:ℕ):ℝ) ≤ q by exact_mod_cast hi) (by push_cast; linarith)
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hk]
    exact h.1.mono (Icc_subset_Icc h1.1 h2.2)
  unfold score
  rw [intervalIntegral.integral_finsetSum (f := fun i t =>
    θ (Y q t (i+1)) * (Y q t (i+1)-Y q t i))
    (fun i hi => intY (Finset.mem_range.mp hi) h)]
  have sum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j => f q ↑j) (n:=q) int
  simp only [Nat.cast_zero, fzero, fmax] at sum
  rw [← sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiq := Finset.mem_range.mp hi
  have res := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=1)
    (g:=θ) (f:=fun t => Y q t (i+1)) (f':=fun t => Y q t (i+1)-Y q t i)
    (by rw [uIcc_of_le zero_le_one];exact shiftCont hiq)
    (fun x hx => shiftDeriv hiq (by simpa using hx))
    (fun x hx => sub_nonneg.mpr ((planY q (Set.Ioo_subset_Icc_self (by simpa using hx))).2.2 _ hiq))
  simp only [Function.comp_apply,Y,add_zero,Nat.cast_add,Nat.cast_one] at res ⊢
  exact res

lemma intscore (q : ℕ) {θ : ℝ → ℝ} (h : Good θ) :
    IntervalIntegrable (fun t => score q θ (Y q t)) volume 0 1 := by
  have b := IntervalIntegrable.sum (Finset.range q) (f:=fun i t =>
    θ (Y q t (i+1)) * (Y q t (i+1)-Y q t i))
    (fun i hi => intY (Finset.mem_range.mp hi) h)
  have w : (fun t => score q θ (Y q t)) =
      ∑ i ∈ Finset.range q, (fun t => θ (Y q t (i+1)) * (Y q t (i+1)-Y q t i)) := by
    funext t
    simp only [score, Finset.sum_apply]
  rw [w]
  exact b


lemma scoreBound {q : ℕ} {θ : ℝ → ℝ} (h : Good θ) {g : ℕ → ℝ} (hg : Plan q g) :
    score q θ g ≤ 1 := by
  unfold score
  calc
    _ ≤ ∑ i ∈ Finset.range q, (g (i+1)-g i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hg.2.2 _ hi')) (h.2 _ (hg.2.1 _ hi')).2
    _ = g q - g 0 := Finset.sum_range_sub g q
    _ ≤ 1 := by rw [hg.1,sub_zero];exact (hg.2.1 _ le_rfl).2

lemma score_le {q : ℕ} {θ : ℝ → ℝ} (h : Good θ) {g : ℕ → ℝ} (hg : Plan q g) :
    score q θ g ≤ worst q θ := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact scoreBound h hp
  exact ⟨g,hg,rfl⟩

lemma integrable_good {θ : ℝ → ℝ} (h : Good θ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable θ volume a b := by
  have ant : AntitoneOn θ (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact h.1.mono (Icc_subset_Icc ha hb)
  exact ant.intervalIntegrable

lemma splitArea (q : ℕ) {θ : ℝ → ℝ} (h : Good θ) :
    (∫ x in (0:ℝ)..1, θ x) = (∫ x in (0:ℝ)..(R q), θ x) +
          ∫ t in (0:ℝ)..1, score q θ (Y q t) := by
  rw [int_shift_score q h]
  have hr : R q ≤ 1 := by rw [←fzero];exact f_le_one (by positivity)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (integrable_good h le_rfl (posR q).le hr)
    (integrable_good h (posR q).le hr le_rfl)).symm

theorem upper (q : ℕ) {θ : ℝ → ℝ} (h : Good θ) :
    (∫ x in (0:ℝ)..1, θ x) - worst q θ ≤ R q := by
  have hr : R q ≤ 1 := by rw [←fzero];exact f_le_one (by positivity)
  rw [splitArea q h]
  have A := intervalIntegral.integral_mono_on (posR q).le
    (integrable_good h le_rfl (posR q).le hr)
    (intervalIntegrable_const (c:=(1:ℝ)))
    (fun x hx => (h.2 x ⟨hx.1,hx.2.trans hr⟩).2)
  have B := intervalIntegral.integral_mono_on zero_le_one (intscore q h)
    (intervalIntegrable_const (c:=worst q θ)) (fun _ hx => score_le h (planY q hx))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_mul] at A B
  linarith

end PriceGrid
end

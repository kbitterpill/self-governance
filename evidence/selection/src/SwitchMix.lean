import Staggered

/-!
# From ordered switches to a mixture within one reward layer

A Bellman reservation value can cut through a positive-height layer.
The following argument integrates that split exactly, even when the
entries and differences of the test array have either sign.
-/

noncomputable section
open MeasureTheory

namespace Selection.Midpoint

def flow (A : ℕ → ℕ → ℝ) (i j : ℕ) := A (i+1) j - A i j

def occupancy (A : ℕ → ℕ → ℝ) (i j : ℕ) :=
  (if j = 0 then 1 else A i (j-1)) - A i j

structure Stair (n k : ℕ) (a : ℝ) (T : ℕ → ℕ → ℝ) : Prop where
  bound : ∀ i, ∀ j < k, T i j ∈ Set.Icc (0:ℝ) a
  time : ∀ j < k, Antitone (fun i => T i j)
  column : ∀ j, j+1 < k → ∀ i, T i j ≤ T i (j+1)
  vanishes : ∀ j < k, T (n-k+j) j = 0

namespace Stair

variable {n k : ℕ} {a : ℝ} {T : ℕ → ℕ → ℝ}

theorem split (S : Stair n k a T) {y : ℝ} (hy : 0 < y) :
    ∃ l, Switches n k l ∧ ∀ j < k, ∀ i, i < l j ↔ y ≤ T i j := by
  classical
  have H (j : ℕ) : ∃ i, j < k → T i j < y :=
    ⟨n-k+j, fun hj => by rw [S.vanishes j hj]; exact hy⟩
  let l (j : ℕ) := Nat.find (H j)
  have hit (j : ℕ) (hj : j < k) : T (l j) j < y := Nat.find_spec (H j) hj
  have deadline (j : ℕ) (hj : j < k) : l j ≤ n-k+j :=
    Nat.find_min' (H j) (fun _ => by rw [S.vanishes j hj]; exact hy)
  have ordered (j : ℕ) (hj : j+1 < k) : l j ≤ l (j+1) :=
    Nat.find_min' (H j) (fun _ => (S.column j hj _).trans_lt (hit (j+1) hj))
  refine ⟨l, ⟨ordered, deadline⟩, ?_⟩
  intro j hj i
  constructor
  · intro hi
    exact le_of_not_gt (fun h => Nat.find_min (H j) hi (fun _ => h))
  · intro h
    exact lt_of_not_ge (fun hle => (not_lt.mpr h)
      ((S.time j hj hle).trans_lt (hit j hj)))

theorem pointwise (S : Stair n k a T) (hn : k ≤ n)
    {A : ℕ → ℕ → ℝ} (hA : ∀ j < k, A 0 j = 0)
    {p b : ℝ} (cert : ∀ l, Switches n k l → b ≤ test n k A p l)
    {y : ℝ} (hy : 0 < y) :
    b ≤ ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range n,
      if y ≤ T i j then flow A i j else p * occupancy A i j := by
  obtain ⟨l,sw,hl⟩ := S.split hy
  apply le_trans (cert l sw)
  apply le_of_eq
  unfold test
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hd := sw.deadline j hj'
  have hle : l j ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  congr 1
  · calc
      A (l j) j = ∑ i ∈ Finset.range (l j), flow A i j := by
        unfold flow
        rw [Finset.sum_range_sub (fun i => A i j), hA j hj', sub_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos ((hl j hj' i).mp (Finset.mem_range.mp hi))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (fun h => (not_lt.mpr (Finset.mem_Ico.mp hi).1) ((hl j hj' i).mpr h))]
    rfl

private theorem interval_of_const {a b u : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ y ∈ Set.Ioc a b, f y = u) :
    IntervalIntegrable f volume a b ∧ (∫ y in a..b, f y) = (b-a)*u := by
  have h : Set.EqOn (fun _ => u) f (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    exact fun y hy => (hf y hy).symm
  refine ⟨IntervalIntegrable.congr h intervalIntegrable_const, ?_⟩
  have e : (∫ y in a..b, f y) = ∫ _ in a..b, u :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h.symm)
  rw [e, intervalIntegral.integral_const, smul_eq_mul]

private theorem two_integrals {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) a) (X Y : ℝ) :
    IntervalIntegrable (fun y => if y ≤ s then X else Y) volume 0 a ∧
    (∫ y in (0:ℝ)..a, if y ≤ s then X else Y) = s*X + (a-s)*Y := by
  let f (y : ℝ) := if y ≤ s then X else Y
  have left := interval_of_const (f := f) (u := X) hs.1
    (fun _ hy => if_pos hy.2)
  have right := interval_of_const (f := f) (u := Y) hs.2
    (fun _ hy => if_neg (not_le.mpr hy.1))
  refine ⟨left.1.trans right.1, ?_⟩
  change (∫ y in (0:ℝ)..a, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals left.1 right.1,
      left.2, right.2, sub_zero]

private theorem sum_int {m : ℕ} {f : ℕ → ℝ → ℝ}
    (h : ∀ i ∈ Finset.range m, IntervalIntegrable (f i) volume 0 a) :
    IntervalIntegrable (fun y => ∑ i ∈ Finset.range m, f i y) volume 0 a := by
  have e : (fun y => ∑ i ∈ Finset.range m, f i y) = ∑ i ∈ Finset.range m, f i := by
    funext y
    rw [Finset.sum_apply]
  rw [e]
  exact IntervalIntegrable.sum (Finset.range m) h

/-- The signed-array certificate for every switch gives exactly its
integrated inequality throughout one layer. -/
theorem mix (S : Stair n k a T) (hn : k ≤ n) (ha : 0 ≤ a)
    {A : ℕ → ℕ → ℝ} (hA : ∀ j < k, A 0 j = 0)
    {p b : ℝ} (cert : ∀ l, Switches n k l → b ≤ test n k A p l) :
    a*b ≤ ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range n,
      (T i j * flow A i j + (a - T i j) * (p * occupancy A i j)) := by
  let f (j i : ℕ) (y : ℝ) :=
    if y ≤ T i j then flow A i j else p * occupancy A i j
  have int (j : ℕ) (hj : j ∈ Finset.range k) (i : ℕ) (_hi : i ∈ Finset.range n) :
      IntervalIntegrable (f j i) volume 0 a :=
    (two_integrals (S.bound i j (Finset.mem_range.mp hj)) _ _).1
  let row (j : ℕ) (y : ℝ) := ∑ i ∈ Finset.range n, f j i y
  have rows (j : ℕ) (hj : j ∈ Finset.range k) :
      IntervalIntegrable (row j) volume 0 a := sum_int (int j hj)
  have hsum := intervalIntegral.integral_mono_on_of_le_Ioo
    (f := fun _ : ℝ => b) (g := fun y => ∑ j ∈ Finset.range k, row j y)
    ha intervalIntegrable_const (sum_int rows)
    (fun _ hy => S.pointwise hn hA cert hy.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_finsetSum rows] at hsum
  apply le_trans hsum
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  unfold row
  rw [intervalIntegral.integral_finsetSum (int j hj)]
  apply Finset.sum_congr rfl
  intro i _
  exact (two_integrals (S.bound i j (Finset.mem_range.mp hj)) _ _).2

end Stair
end Selection.Midpoint

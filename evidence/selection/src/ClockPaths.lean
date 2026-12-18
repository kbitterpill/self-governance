import SwitchMix

/-!
# A finite array as an occupancy path

Column j of A counts histories with more than j acceptances.  In the
bundled path it is U (j+1), because U 0 denotes the source.  The cells
of the rate function are open on the left and closed on the right.
The interpolated heights agree at both ends of every cell.
-/

noncomputable section

open MeasureTheory Set Finset
open Selection.Midpoint

namespace Selection.Clock

structure Schedule (N k : ℕ) where
  positive : 0 < N
  A : ℕ → ℕ → ℝ
  X : ℕ → ℕ → ℝ
  start : ∀ j < k, A 0 j = 0
  step : ∀ i < N, ∀ j < k, A (i+1) j = A i j + X i j
  nonneg : ∀ i < N, ∀ j < k, 0 ≤ X i j
  legal : ∀ i < N, ∀ j < k, X i j ≤ occupancy A i j

variable {N k : ℕ}

def mark (N i : ℕ) : ℝ := (i : ℝ) / N

def elapsed (N i : ℕ) (t : ℝ) : ℝ := (N : ℝ) * t - i

theorem posCast (h : 0 < N) : 0 < (N : ℝ) := by exact_mod_cast h

@[simp] theorem mark_zero (N : ℕ) : mark N 0 = 0 := by simp [mark]

theorem mark_end (h : 0 < N) : mark N N = 1 := by
  exact div_self (posCast h).ne'

theorem mark_mono (N : ℕ) : Monotone (mark N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)

theorem mark_mul (h : 0 < N) (i : ℕ) : (N : ℝ) * mark N i = i :=
  mul_div_cancel₀ _ (posCast h).ne'

theorem elapsed_mem (h : 0 < N) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    elapsed N i t ∈ Set.Icc (0 : ℝ) 1 := by
  have lo := mul_le_mul_of_nonneg_left ht.1 (posCast h).le
  have hi := mul_le_mul_of_nonneg_left ht.2 (posCast h).le
  rw [mark_mul h] at lo hi
  push_cast at hi
  exact ⟨sub_nonneg.mpr lo, by unfold elapsed; linarith only [hi]⟩

theorem cover (h : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i < N, t ∈ Set.Icc (mark N i) (mark N (i+1)) := by
  have aux (m : ℕ) (hm : 0 < m) (hle : t ≤ mark N m) :
      ∃ i < m, t ∈ Set.Icc (mark N i) (mark N (i+1)) := by
    induction m with
    | zero => omega
    | succ i ih =>
      by_cases hi : mark N i ≤ t
      · exact ⟨i, Nat.lt_succ_self _, hi, hle⟩
      have hip : 0 < i := by
        by_contra! he
        rw [show i = 0 by omega, mark_zero] at hi
        exact hi ht.1
      obtain ⟨j, hj, hit⟩ := ih hip (le_of_not_ge hi)
      exact ⟨j, Nat.lt_succ_of_lt hj, hit⟩
  exact aux N h (by rw [mark_end h]; exact ht.2)

def ramp (N i : ℕ) (t : ℝ) := max 0 (min 1 (elapsed N i t))

theorem ramp_low (h : 0 < N) {i : ℕ} {t : ℝ} (ht : t ≤ mark N i) :
    ramp N i t = 0 := by
  have hl := mul_le_mul_of_nonneg_left ht (posCast h).le
  rw [mark_mul h] at hl
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hl))

theorem ramp_high (h : 0 < N) {i : ℕ} {t : ℝ} (ht : mark N (i+1) ≤ t) :
    ramp N i t = 1 := by
  have hl := mul_le_mul_of_nonneg_left ht (posCast h).le
  rw [mark_mul h] at hl
  push_cast at hl
  unfold ramp
  rw [min_eq_left (show 1 ≤ elapsed N i t by unfold elapsed; linarith only [hl]),
    max_eq_right zero_le_one]

theorem ramp_inside (h : 0 < N) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    ramp N i t = elapsed N i t := by
  have he := elapsed_mem h ht
  rw [ramp, min_eq_right he.2, max_eq_right he.1]

namespace Schedule

variable (G : Schedule N k)

def height (j : ℕ) (t : ℝ) :=
  ∑ i ∈ range N, ramp N i t * G.X i j

def path : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => G.height j

def rate (j : ℕ) (t : ℝ) :=
  ∑ i ∈ range N, if mark N i < t ∧ t ≤ mark N (i+1) then (N:ℝ)*G.X i j else 0

theorem accepted {m j : ℕ} (hm : m ≤ N) (hj : j < k) :
    (∑ i ∈ range m, G.X i j) = G.A m j := by
  induction m with
  | zero => simp [G.start j hj]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega), G.step i hm j hj]

theorem height_zero (j : ℕ) {t : ℝ} (ht : t ≤ 0) : G.height j t = 0 := by
  apply sum_eq_zero
  intro i _
  have hi : 0 ≤ mark N i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [ramp_low G.positive (ht.trans hi), zero_mul]

theorem height_one {j : ℕ} (hj : j < k) {t : ℝ} (ht : 1 ≤ t) :
    G.height j t = G.A N j := by
  rw [← G.accepted le_rfl hj]
  apply sum_congr rfl
  intro i hi
  have hl : mark N (i+1) ≤ mark N N := mark_mono N (mem_range.mp hi)
  rw [mark_end G.positive] at hl
  rw [ramp_high G.positive (hl.trans ht), one_mul]

theorem height_cont (j : ℕ) : Continuous (G.height j) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.max
    (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))).mul
    continuous_const

theorem height_mono {j : ℕ} (hj : j < k) : Monotone (G.height j) := by
  intro s t hst
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (G.nonneg i (mem_range.mp hi) j hj)
  exact max_le_max le_rfl (min_le_min le_rfl
    (sub_le_sub (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N)) le_rfl))

theorem height_on {i j : ℕ} (hi : i < N) (hj : j < k) {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    G.height j t = G.A i j + elapsed N i t * G.X i j := by
  unfold height
  rw [← sum_range_add_sum_Ico _ hi, sum_range_succ]
  have earlier : (∑ l ∈ range i, ramp N l t * G.X l j) = G.A i j := by
    rw [← G.accepted hi.le hj]
    apply sum_congr rfl
    intro l hl
    rw [ramp_high G.positive ((mark_mono N (mem_range.mp hl)).trans ht.1), one_mul]
  have later : (∑ l ∈ Finset.Ico (i+1) N, ramp N l t * G.X l j) = 0 := by
    apply sum_eq_zero
    intro l hl
    rw [ramp_low G.positive (ht.2.trans (mark_mono N (mem_Ico.mp hl).1)), zero_mul]
  rw [earlier, ramp_inside G.positive ht, later, add_zero]

theorem rate_on {i : ℕ} (hi : i < N) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc (mark N i) (mark N (i+1))) :
    G.rate j t = (N:ℝ)*G.X i j := by
  unfold rate
  rw [sum_eq_single_of_mem i (mem_range.mpr hi), if_pos (And.intro ht.1 ht.2)]
  intro l _ hne
  apply if_neg
  intro hlt
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (not_lt.mpr (hlt.2.trans (mark_mono N hl))) ht.1
  · exact (not_lt.mpr (ht.2.trans (mark_mono N hl))) hlt.1

theorem reserve {i j : ℕ} (hi : i < N) (hj : j < k) {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    occupancy G.A i j - elapsed N i t * G.X i j ≤ G.path j t - G.path (j+1) t := by
  have hpre : (if j = 0 then 1 else G.A i (j-1)) ≤ G.path j t := by
    cases j with
    | zero => simp [path]
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, path]
      rw [G.height_on hi (by omega : j < k) ht]
      exact le_add_of_nonneg_right (mul_nonneg (elapsed_mem G.positive ht).1
        (G.nonneg i hi j (by omega)))
  rw [path, G.height_on hi hj ht, occupancy]
  linarith only [hpre]

theorem path_ordered {j : ℕ} (hj : j < k) (t : ℝ) :
    G.path (j+1) t ≤ G.path j t := by
  have inside (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      G.path (j+1) s ≤ G.path j s := by
    obtain ⟨i,hi,ht⟩ := cover G.positive hs
    have hm := mul_le_of_le_one_left (G.nonneg i hi j hj)
      (elapsed_mem G.positive ht).2
    have hn := hm.trans (G.legal i hi j hj)
    exact sub_nonneg.mp ((sub_nonneg.mpr hn).trans (G.reserve hi hj ht))
  rcases le_total t 0 with h | h
  · rw [path, G.height_zero j h]
    cases j with
    | zero => exact zero_le_one
    | succ j => rw [path, G.height_zero j h]
  rcases le_total t 1 with ht | ht
  · exact inside _ ⟨h,ht⟩
  have he (l : ℕ) (hl : l ≤ k) : G.path l t = G.path l 1 := by
    cases l with
    | zero => rfl
    | succ l =>
      rw [path, G.height_one hl ht, G.height_one hl le_rfl]
  rw [he (j+1) hj, he j hj.le]
  exact inside _ ⟨zero_le_one,le_rfl⟩

theorem integral_cell {i : ℕ} (hi : i < N) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (mark N i) (mark N (i+1))) :
    IntervalIntegrable (G.rate j) volume (mark N i) t ∧
    (∫ x in mark N i..t, G.rate j x) = elapsed N i t * G.X i j := by
  have e : Set.EqOn (G.rate j) (fun _ => (N:ℝ)*G.X i j) (Set.uIoc (mark N i) t) := by
    rw [Set.uIoc_of_le ht.1]
    exact fun _ hx => G.rate_on hi j ⟨hx.1, hx.2.trans ht.2⟩
  refine ⟨IntervalIntegrable.congr e.symm intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e),
    intervalIntegral.integral_const, smul_eq_mul, elapsed]
  linear_combination -(G.X i j) * mark_mul G.positive i

theorem integral_to_mark {m j : ℕ} (hm : m ≤ N) (hj : j < k) :
    IntervalIntegrable (G.rate j) volume 0 (mark N m) ∧
    (∫ x in (0:ℝ)..mark N m, G.rate j x) = G.A m j := by
  induction m with
  | zero => simp [G.start j hj]
  | succ i ih =>
    obtain ⟨hprev,eprev⟩ := ih (by omega)
    obtain ⟨hnext,enext⟩ := G.integral_cell hm j
      (Set.right_mem_Icc.mpr (mark_mono N (Nat.le_succ i)))
    refine ⟨hprev.trans hnext, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hprev hnext, eprev, enext,
      G.step i hm j hj, elapsed, mark_mul G.positive]
    push_cast
    ring

theorem integral_to {j : ℕ} (hj : j < k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..t, G.rate j x) = G.height j t := by
  obtain ⟨i,hi,hcell⟩ := cover G.positive ht
  obtain ⟨hprev,eprev⟩ := G.integral_to_mark hi.le hj
  obtain ⟨hnext,enext⟩ := G.integral_cell hi j hcell
  rw [← intervalIntegral.integral_add_adjacent_intervals hprev hnext, eprev, enext,
    G.height_on hi hj hcell]

/-- The same interpolation works at every intensity. -/
def paths : Paths k where
  U := G.path
  u := G.rate
  source := fun _ => rfl
  cont := by
    intro j _
    cases j with
    | zero => exact continuous_const
    | succ j => exact G.height_cont j
  mono := by
    intro j hj
    cases j with
    | zero => exact fun _ _ _ => le_rfl
    | succ j => exact G.height_mono hj
  before := fun j _ _ ht => G.height_zero j ht
  after := by
    intro j hj t ht
    cases j with
    | zero => rfl
    | succ j => rw [path, G.height_one hj ht, G.height_one hj le_rfl]
  ordered := fun _ hj t => G.path_ordered hj t
  integrable := by
    intro j hj
    have h := (G.integral_to_mark le_rfl hj).1
    rw [mark_end G.positive] at h
    exact h
  primitive := fun _ hj _ ht => G.integral_to hj ht

theorem accepted_le {j : ℕ} (hj : j < k) :
    ∑ i ∈ range N, G.X i j ≤ 1 := by
  have upper (l : ℕ) (hl : l ≤ k) : G.path l 1 ≤ 1 := by
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (G.path_ordered hl 1).trans (ih (by omega))
  have h := upper (j+1) hj
  rw [path, G.height_one hj le_rfl] at h
  rw [G.accepted le_rfl hj]
  exact h

end Schedule
end Selection.Clock

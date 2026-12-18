import ClockTransfer
import StoppedDirectCheck

/-!
# The sharp finite guarantee as an infimum of ratios

The supremum problem for the online buyer is represented by independent
continuation trees. Finite laws here may have arbitrary real weights, atoms
with equal rewards and zero-mass labels. No assumed universal policy or
limit enters the definition.
-/
noncomputable section
open Finset Filter Topology Selection.Midpoint Selection.Clock
namespace Selection.Horizons

def ratios (k n : ℕ) : Set ℝ :=
  {z | ∃ m : ℕ, ∃ D : Law (Fin m), 0 < D.prophet n k ∧ z = D.online n k / D.prophet n k}

def gamma (k n : ℕ) : ℝ := sInf (ratios k n)
def beta (k : ℕ) : ℝ := limsup (gamma k) atTop

variable {k n m : ℕ}

theorem live_nonneg (D : Law (Fin m)) (n k : ℕ) : 0 ≤ D.online n k := by
  induction n generalizing k with
  | zero => simp [Law.online]
  | succ n ih =>
    cases k with
    | zero => simp [Law.online]
    | succ k =>
      rw [Law.online]
      exact sum_nonneg fun x _ => mul_nonneg (D.weight_nn x) (le_max_of_le_left (ih _))

theorem full_nonneg (D : Law (Fin m)) (hn : k ≤ n) : 0 ≤ D.prophet n k := by
  unfold Law.prophet Law.expectation
  apply sum_nonneg
  intro s _
  apply mul_nonneg (prod_nonneg (fun _ _ => D.weight_nn _))
  exact (D.bestSum_greatest s hn).2 ⟨∅,by simp,by simp⟩

def certain : Law (Fin 1) where
  weight _ := 1
  reward _ := 1
  weight_nn _ := zero_le_one
  reward_nn _ := zero_le_one
  total := by simp

theorem certain_online (n k : ℕ) : certain.online n k ≤ k := by
  induction n generalizing k with
  | zero => simp [Law.online]
  | succ n ih =>
    cases k with
    | zero => simp [Law.online]
    | succ k =>
      rw [Law.online,Fintype.sum_unique]
      change 1 * max _ ((1:ℝ)+certain.online n k) ≤ _
      rw [one_mul]
      exact max_le (ih _) (by push_cast; linarith only [ih k])

theorem certain_prophet (hn : k ≤ n) : (k:ℝ) ≤ certain.prophet n k := by
  rw [Law.prophet, Law.expectation, Fintype.sum_unique]
  simp only [show certain.weight = fun _ => (1:ℝ) from rfl, prod_const_one, one_mul]
  refine (certain.bestSum_greatest _ hn).2 ?_
  refine ⟨univ.map (Fin.castLEEmb hn),?_,?_⟩
  · simp
  · simp [certain]

theorem ratios_nonempty (hk : 0 < k) (hn : k ≤ n) : (ratios k n).Nonempty :=
  ⟨_,1,certain,lt_of_lt_of_le (by positivity : 0 < (k:ℝ)) (certain_prophet hn),rfl⟩

theorem ratio_nonneg {z : ℝ} (hz : z ∈ ratios k n) : 0 ≤ z := by
  obtain ⟨m,D,hp,rfl⟩ := hz
  exact div_nonneg (live_nonneg D _ _) hp.le

theorem ratios_bounded (k n : ℕ) : BddBelow (ratios k n) :=
  ⟨0, fun _ h => ratio_nonneg h⟩

theorem gamma_le_ratio (D : Law (Fin m)) (hp : 0 < D.prophet n k) :
    gamma k n ≤ D.online n k / D.prophet n k :=
  csInf_le (ratios_bounded k n) ⟨m,D,hp,rfl⟩

theorem box (hk : 0 < k) (hn : k ≤ n) : gamma k n ∈ Set.Icc (0:ℝ) 1 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (k:ℝ)) (certain_prophet hn)
  exact ⟨le_csInf (ratios_nonempty hk hn) fun _ h => ratio_nonneg h,
    (gamma_le_ratio certain hp).trans ((div_le_one hp).mpr
      ((certain_online n k).trans (certain_prophet hn)))⟩

theorem valid (hk : 0 < k) (hn : k ≤ n) : Valid n k (gamma k n) := by
  intro m D
  rcases lt_or_ge 0 (D.prophet n k) with pos|neg
  · exact (le_div_iff₀ pos).mp (gamma_le_ratio D pos)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (box hk hn).1 neg) (live_nonneg D _ _)

theorem lower {η : ℝ} (hk : 0 < k) (hn : k ≤ n) (h : Valid n k η) :
    η ≤ gamma k n := by
  apply le_csInf (ratios_nonempty hk hn)
  rintro _ ⟨m,D,hp,rfl⟩
  exact (le_div_iff₀ hp).mpr (h m D)

theorem beta_nonneg (hk : 0 < k) : 0 ≤ beta k := by
  have lo : ∀ᶠ n in atTop, 0 ≤ gamma k n :=
    (eventually_ge_atTop k).mono fun _ h => (box hk h).1
  have hi : ∀ᶠ n in atTop, gamma k n ≤ 1 :=
    (eventually_ge_atTop k).mono fun _ h => (box hk h).2
  exact le_limsup_of_frequently_le lo.frequently (isBoundedUnder_of_eventually_le hi)

/-- Ordinary equiprobable witnesses apply to the actual infimum, at
all large n with slack that is uniform in n. -/
theorem cost (hk : 0 < k) : 0.153+0.060/√k < √k*(1-beta k) := by
  have kp : 0 < √(k:ℝ) := by positivity
  obtain ⟨ε,he,hard⟩ := SelectionStop.hard_instances hk
  let b := (0.153+0.060/√k+ε)/√k
  have cap : beta k ≤ 1-b := by
    have lo : ∀ᶠ n in atTop, 0 ≤ gamma k n :=
      (eventually_ge_atTop k).mono fun _ h => (box hk h).1
    refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lo) ?_
    filter_upwards [eventually_ge_atTop k,hard] with n hn hi
    obtain ⟨m,_,D,_,gap⟩ := hi
    have cmp := (valid hk hn m D).trans_lt gap
    exact (lt_of_mul_lt_mul_right cmp (full_nonneg D hn)).le
  have eq : √(k:ℝ)*b=0.153+0.060/√k+ε := by unfold b; field_simp
  linarith only [he,eq,mul_le_mul_of_nonneg_left cap kp.le]

#print axioms cost
end Selection.Horizons

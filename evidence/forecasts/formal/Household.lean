import Saving
import Long
import FeeCompare

/-!
One record interpreted in the full recursive consumption model. All monetary
quantities are levels. The two transfer prices are 1/1.02 and 1/1.04.
-/
noncomputable section
namespace Future.Model

/-- Consumers with a bounded stationary continuation. The first choice
alone bounds the next forecast. Both choices together identify partial
naivete and restrict the outcome when tomorrow's account must close. -/
theorem household (M : Model) (q : M.q = 25/26)
    (one : Best M.U M.W (50/51) M.d (13004/51) 154)
    (two : Best M.U M.W M.q M.d 154 (26/25))
    (bounded : ∃ K, ∀ w, 0 ≤ w → M.W w ≤ K) :
    (M.d < M.e ∧ M.e < M.e+M.g*(M.e-M.l)) ∧
    (∀ T, Best M.U M.W M.q M.e 154 T → 52/3 < T ∧ 154-M.q*T < 412/3) ∧
    (∀ z, Best M.U M.U.u (50/51) M.d (13004/51) z → 153 ≤ 13004/51-(50/51)*z) ∧
    (∀ f, 0 ≤ 104+f → M.U.u 104 + M.d*M.W 154 ≤
       M.U.u (104+f)+M.d*M.U.u 154 → 49/52 ≤ f) ∧
    (∀ V : M.Menus (50/51),
       V.active (13004/51) - V.closed (13004/51) <
         (V.planned (13004/51) + M.g*(V.planned (13004/51)-V.tempted (13004/51))) -
         (V.plannedClosed (13004/51) + M.g*(V.plannedClosed (13004/51) -
           V.temptedClosed (13004/51)))) := by
  have mz : (104:ℝ)+(50/51)*154 = 13004/51 := by norm_num
  have z : (153:ℝ)+M.q*(26/25) = 154 := by rw [q]; norm_num
  have D : M.Record (50/51) 104 153 (26/25) :=
    ⟨by rw [q]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by rw [z,mz]; exact one, by rw [z]; exact two⟩
  obtain ⟨h,_,v,f⟩ := M.example_record q D bounded
  refine ⟨h,?_,?_,f,?_⟩
  · intro T pred
    have r := M.strong_example q D T pred
    refine ⟨r, ?_⟩
    rw [q]
    linarith
  · intro s H
    exact v _ s (by linarith) (by rw [mz]; exact H)
  · intro V
    exact (D.menus (by rw [q]; norm_num) V (by rw [z,mz])).2

/-- Exact rates and quantities are not needed. These sufficient comparisons
hold throughout the specified rounding ranges for the two purchases and
last balance, at the same price levels. -/
theorem rounded (M : Model) (q : M.q = 25/26) {x y t T : ℝ}
    (hx : 207/2 ≤ x ∧ x ≤ 209/2) (hy : 305/2 ≤ y ∧ y ≤ 307/2)
    (ht : 27/50 ≤ t ∧ t ≤ 77/50)
    (one : Best M.U M.W (50/51) M.d (x+(50/51)*(y+M.q*t)) (y+M.q*t))
    (two : Best M.U M.W M.q M.d (y+M.q*t) t)
    (forecast : Best M.U M.W M.q M.e (y+M.q*t) T) : 15 < T-t := by
  have D : M.Record (50/51) x y t :=
    ⟨by rw [q]; norm_num, by norm_num, by linarith, by linarith, by linarith, one,two⟩
  have rate : (50/51)*(1-M.q) ≤ M.q*M.q := by rw [q]; norm_num
  have room : (1-50/51)*(y+M.q*t-x) ≤ (50/51)*(x-t) := by rw [q]; linarith
  have h := D.long_bound rate room forecast
  rw [q] at h
  linarith

#print axioms Future.Model.strong_initial_example
#print axioms Future.Model.Record.long_step
#print axioms Future.Model.household
#print axioms Future.Model.rounded
end Future.Model

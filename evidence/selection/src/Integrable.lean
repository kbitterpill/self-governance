import EveryCapacity
import GeneralEmbed

/-!
# All Borel laws of finite positive mean

Here the benchmark is the integral of the best subset of the realized
product sample. The online value is the integral Bellman recursion.
Both objectives agree with the original finite ones on every finite law.
-/
noncomputable section
open Filter Topology Finset MeasureTheory
open Selection.Midpoint Selection.General
namespace Selection.Horizons

variable {n k : ℕ}

def borelRatios (k n : ℕ) : Set ℝ :=
  {z | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Integrable id ν ∧
         (∀ᵐ x ∂ν, 0 ≤ x) ∧ 0 < (∫ x, x ∂ν) ∧
            z = online ν id n k / prophet ν id n k}

def guarantee (k n : ℕ) := sInf (borelRatios k n)

lemma prophet_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 < (∫ x, x ∂ν)) :
    0 < prophet ν id n k := by
  let i : Fin n := ⟨0,hn⟩
  have eq : (∫ s : Fin n → ℝ, s i ∂iid ν n) = ∫ x, x ∂ν :=
    pullback_integral (coordinate_preserving ν i) hi.aestronglyMeasurable
  rw [←eq] at pos
  refine pos.trans_le (integral_mono (coordinate_int hi i) (sample_int hi n k) ?_)
  intro s
  have h := best_ge s (s:={i}) (by simp; omega : ({i} : Finset _).card ≤ k)
  rw [sum_singleton] at h
  exact h

lemma positive_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hx : ∀ᵐ x ∂ν, 0 ≤ x) (hp : 0 < prophet ν id n k) :
    0 < (∫ x, x ∂ν) := by
  let f := fun i : Fin n => fun s : Fin n → ℝ => |s i|
  have fi (i : Fin n) : Integrable (f i) (iid ν n) := coordinate_int hi.abs i
  have av (i : Fin n) : (∫ s, f i s ∂iid ν n) = ∫ x, x ∂ν := by
    refine (pullback_integral (coordinate_preserving ν i) hi.abs.aestronglyMeasurable).trans ?_
    exact integral_congr_ae (hx.mono fun _ h => abs_of_nonneg h)
  have cmp : prophet ν id n k ≤ n * (∫ x, x ∂ν) := by
    calc
      _ ≤ ∫ s, ∑ i, f i s ∂iid ν n := integral_mono (sample_int hi n k)
        (integrable_finsetSum _ fun i _ => fi i) (fun s => best_le k s)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => fi i)]
        simp only [av,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact pos_of_mul_pos_right (hp.trans_le cmp) (Nat.cast_nonneg _)

theorem finite_inside (h : k ≤ n) : ratios k n ⊆ borelRatios k n := by
  rintro z ⟨m,D,pos,rfl⟩
  have hp := embed_prophet D h
  refine ⟨realLaw D,realLaw_prob D,realLaw_integrable D,realLaw_nonnegative D,
    positive_mean _ (realLaw_integrable D) (realLaw_nonnegative D)
       (show 0 < prophet (realLaw D) id n k by rw [hp]; exact pos), ?_⟩
  rw [hp,embed_online]

theorem guarantee_eq (hk : 0 < k) (h : k ≤ n) : guarantee k n = gamma k n := by
  have ne := ratios_nonempty hk h
  have lower' : ∀ z ∈ borelRatios k n, gamma k n ≤ z := by
    rintro _ ⟨ν,hν,hi,hx,pos,rfl⟩
    have hp := prophet_pos ν hi (hk.trans_le h) hk pos
    exact (le_div_iff₀ hp).mpr (valid_borel h (valid hk h) ν hi)
  refine le_antisymm (le_csInf ne ?_) (le_csInf (ne.mono (finite_inside h)) lower')
  exact fun _ hz => csInf_le ⟨gamma k n,fun _ hu => lower' _ hu⟩ (finite_inside h hz)

theorem all_rewards {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hi : Integrable X μ)
    (hk : 0 < k) (hn : k ≤ n) :
    (beta k+0.004*√k/n)*prophet μ X n k ≤ online μ X n k :=
  valid_integrable hn (fun _ D => by_law D hk hn) hi

#print axioms finite_inside
#print axioms guarantee_eq
#print axioms all_rewards
end Selection.Horizons

import HighUrn
import HighShort

/-!
# All high-share horizons on finite nonnegative i.i.d. laws

The sole external numerical input is the competition-cost inequality.
The online and offline objectives use the original reward labels and
probabilities. A zero prophet value needs no separate treatment.
-/

open Real Selection.Midpoint
noncomputable section
namespace SelectionHigh

/-- The result remains valid with a weak cost bound. -/
theorem high_law_of_le {ι : Type*} [Fintype ι] (D : Law ι)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k)
    {β : ℝ} (hb : 0.153+0.060/√k ≤ √k*(1-β)) :
    (β+0.004*√k/n)*D.prophet n k ≤ D.online n k := by
  by_cases hr : k+3 ≤ n
  · exact urn_common D hm hr hb
  · exact short_law D hk hn hm (by omega) hb

/-- Main high-share interface. No beta-law, threshold or inventory
assumptions are required. -/
theorem high_law {ι : Type*} [Fintype ι] (D : Law ι)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k)
    {β : ℝ} (hb : 0.153+0.060/√k < √k*(1-β)) :
    (β+0.004*√k/n)*D.prophet n k ≤ D.online n k :=
  high_law_of_le D hk hn hm hb.le

/-- Expose both optimization interpretations on the original finite
law alongside the high-share guarantee. -/
theorem high_optima {ι : Type*} [Fintype ι] (D : Law ι)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k)
    {β : ℝ} (hb : 0.153+0.060/√k < √k*(1-β)) :
    IsGreatest {v | D.attainable n k v} (D.online n k) ∧
    (∀ sample : Fin n → ι, IsGreatest
      {v | ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, D.reward (sample i)) = v}
      (D.bestSum k sample)) ∧
    (β+0.004*√k/n)*D.prophet n k ≤ D.online n k :=
  ⟨D.online_greatest n k,fun sample => D.bestSum_greatest sample hn,high_law D hk hn hm hb⟩

#print axioms threshold_step
#print axioms urn_value
#print axioms urn_strong
#print axioms static_value
#print axioms static_compare
#print axioms central_anti
#print axioms short_scalar
#print axioms short_law
#print axioms high_law_of_le
#print axioms high_law
#print axioms high_optima

end SelectionHigh

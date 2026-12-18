import Guarantee
import HighCheck

/-!
# From count inequalities to a simultaneous theorem

The limiting ratio is defined here by a limsup of the actual finite
guarantees. In particular convergence is a consequence, not a hypothesis.
-/

noncomputable section
open Filter Topology Selection.Midpoint Selection.Clock
namespace Selection.Horizons

def countBound (k n : ℕ) (x : ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, x*binCount n k p + 0.004*√k*p ≤
    p*(k:ℝ)/2 + (1-p/2)*x*count k (adjusted n k p)

variable {k n m : ℕ}

theorem small_share (hk : 0 < k) (hn : k ≤ n)
    (h : countBound k n (beta k)) :
    Valid n k (beta k+0.004*√k/n) := by
  refine limsup_compare hk hn (γ := gamma k) (fun _ => valid hk) (fun _ => box hk) ?_
  intro p hp
  apply le_trans _ (h p hp)
  rw [add_mul]
  apply add_le_add le_rfl
  have pos : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
  exact (mul_le_mul_of_nonneg_left (bin_le_mean n k hp)
    (by positivity : 0 ≤ 0.004*√(k:ℝ)/n)).trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ pos.ne'])

theorem large_share (hk : 0 < k) (hn : k ≤ n) (hm : 39*n ≤ 50*k) :
    Valid n k (beta k+0.004*√k/n) := by
  intro m D
  exact SelectionHigh.high_law D hk hn hm (cost hk)

def compared (k n : ℕ) := beta k + 0.004*√k/n ≤ gamma k n

theorem compare (hk : 0 < k) (hn : k ≤ n)
    (hc : 50*k ≤ 39*n → countBound k n (beta k)) :
    compared k n := by
  apply lower hk hn
  rcases le_total (39*n) (50*k) with hu|hl
  · exact large_share hk hn hu
  · exact small_share hk hn (hc hl)

theorem positive_gap (hk : 0 < k) (hn : k ≤ n) (h : compared k n) :
    beta k < gamma k n := by
  unfold compared at h
  have hp : 0 < n := hk.trans_le hn
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h

theorem convergence (hk : 0 < k)
    (h : ∀ n, k ≤ n → compared k n) :
    Tendsto (gamma k) atTop (𝓝 (beta k)) := by
  have lo : ∀ᶠ n in atTop, beta k ≤ gamma k n :=
    (eventually_ge_atTop k).mono fun n hn => (positive_gap hk hn (h n hn)).le
  have hi : ∀ᶠ n in atTop, gamma k n ≤ 1 :=
    (eventually_ge_atTop k).mono fun _ hn => (box hk hn).2
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi) lo) le_rfl
    (isBoundedUnder_of_eventually_le hi) (isBoundedUnder_of_eventually_ge lo)

theorem infimum_eq (hk : 0 < k) (h : ∀ n, k ≤ n → compared k n) :
    sInf (gamma k '' Set.Ici k) = beta k := by
  have nonempty : (gamma k '' Set.Ici k).Nonempty := ⟨_,k,Set.self_mem_Ici,rfl⟩
  have below : ∀ z ∈ gamma k '' Set.Ici k, beta k ≤ z := by
    rintro _ ⟨n,hn,rfl⟩
    exact (positive_gap hk hn (h n hn)).le
  refine le_antisymm (ge_of_tendsto (convergence hk h) ?_) (le_csInf nonempty below)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact csInf_le ⟨beta k,fun _ hz => below _ hz⟩ ⟨n,hn,rfl⟩

#print axioms large_share
#print axioms small_share
#print axioms convergence
#print axioms infimum_eq
end Selection.Horizons

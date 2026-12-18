import ClockBellman
import ClockLimit
import ClockLaw

/-!
# From optimal finite experiments to the limiting count comparison

No stochastic continuous policy is assumed. A transformed finite law
at each large N attains its Bellman value through a legal schedule.
Interpolate, transfer, and take the limit along a subsequence.
-/

noncomputable section
open Finset Filter Topology Selection.Midpoint

namespace Selection.Clock

variable {N n k : ℕ}

/-- The finite-array bridge in the original zero-based notation.
The single path is chosen before the intensity z. -/
theorem clock_interpolation (hN : 0 < N)
    (A X W : ℕ → ℕ → ℝ)
    (h0 : ∀ j < k, A 0 j = 0)
    (hstep : ∀ i < N, ∀ j < k, A (i+1) j = A i j + X i j)
    (hW : ∀ i < N, ∀ j < k, W i j = (if j = 0 then 1 else A i (j-1)) - A i j)
    (hx : ∀ i < N, ∀ j < k, 0 ≤ X i j)
    (hl : ∀ i < N, ∀ j < k, X i j ≤ W i j) :
    ∃ P : Paths k,
      (∀ i < N, ∀ j < k, ∀ t ∈ Set.Icc (mark N i) (mark N (i+1)),
        P.U (j+1) t = A i j + elapsed N i t * X i j) ∧
      (∀ i < N, ∀ j < k, ∀ t ∈ Set.Ioo (mark N i) (mark N (i+1)),
        P.u j t = (N:ℝ)*X i j ∧ HasDerivAt (P.U (j+1)) ((N:ℝ)*X i j) t) ∧
      ∀ z ≥ (0:ℝ), (∑ j ∈ range k, ∑ i ∈ range N, min (X i j) (z * W i j / N)) -
        z*k/(2*N) ≤ P.coverage z := by
  let G : Schedule N k := ⟨hN,A,X,h0,hstep,hx,
    fun i hi j hj => (hl i hi j hj).trans_eq (hW i hi j hj)⟩
  refine ⟨G.paths,fun _ hi _ hj _ ht => G.paths_on hi hj ht, ?_, ?_⟩
  · intro i hi j hj t ht
    exact ⟨G.rate_on hi j ⟨ht.1,ht.2.le⟩,G.paths_deriv hi hj ht⟩
  · intro z hz
    apply le_trans _ (G.coverage_lower z hz)
    apply le_of_eq
    unfold Schedule.lower Schedule.finite
    congr 1
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [hW i (mem_range.mp hi) j (mem_range.mp hj), mul_div_right_comm]
    rfl

theorem adjusted_le (hn : k ≤ n) (hN : 2*n ≤ N+k) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) : adjusted n k p ≤ N := by
  have hq : 0 < 1-p/2 := by linarith only [hp.2]
  have hn' : 2*(n:ℝ) ≤ (N:ℝ)+k := by exact_mod_cast hN
  have hscale : 2*scale n k ≤ (N:ℝ) := by unfold scale; linarith only [hn']
  have hs : 0 ≤ scale n k := by
    have : (k:ℝ) ≤ n := by exact_mod_cast hn
    unfold scale
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply (div_le_iff₀ hq).mpr
  have t := mul_le_of_le_one_left hs hp.2
  have u := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) N) hp.2
  linarith only [t,u,hscale]

/-- An ordinary finite law with the adjusted probabilities divided by N. -/
def tilted (D : Layers) (hk : 0 < k) (hn : k ≤ n) (hN : 2*n ≤ N+k) : Layers where
  size := D.size
  height r := D.height r * (1-D.prob r/2)
  prob r := adjusted n k (D.prob r) / N
  nonneg r hr := ((D.transformed_valid hk hn).1 r hr).1
  rank := by
    intro r hr
    have hnpos := posCast (by omega : 0 < N)
    exact ⟨div_nonneg ((D.transformed_valid hk hn).1 r hr).2 hnpos.le,
      (div_le_one hnpos).mpr (adjusted_le hn hN (D.rank r hr))⟩
  nested r hr := div_le_div_of_nonneg_right ((D.transformed_valid hk hn).2 r hr)
    (Nat.cast_nonneg N)

theorem tilted_positive {ι : Type*} [Fintype ι] (D : Law ι) (hk : 0 < k)
    (hn : k ≤ n) (hN : 2*n ≤ N+k) :
    ∀ r < (tilted D.layers hk hn hN).size, 0 < (tilted D.layers hk hn hN).height r := by
  intro r hr
  have h := D.layers.rank r hr
  exact mul_pos (sub_pos.mpr (D.level_lt (Nat.lt_succ_self r) hr))
    (show 0 < 1-D.layers.prob r/2 by linarith only [h.2])

theorem tilted_sum (D : Layers) (hk : 0 < k) (hn : k ≤ n) (hN : 2*n ≤ N+k)
    (B : ℝ → ℝ) :
    (tilted D hk hn hN).layerSum B = D.transformed n k (fun z => B (z / N)) := by
  unfold Layers.layerSum Layers.transformed
  apply sum_congr rfl
  intro r _
  exact mul_assoc _ _ _

private theorem split_cost (D : Layers) (n k : ℕ) (C E : ℝ → ℝ) :
    D.layerSum (transferPayoff n k (fun z => C z - E z)) =
      D.layerSum (fun p => p*(k:ℝ)/2-(1-p/2)*E (adjusted n k p)) +
        D.transformed n k C := by
  unfold Layers.transformed Layers.layerSum transferPayoff
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

def approx (n k N : ℕ) (g : ℝ) :=
  transferPayoff n k (fun z => g * binCount N k (z / N) - z*k/(2*N))

/-- Only the transformed finite law is needed at horizon N. -/
theorem finite_transfer {ι : Type*} [Fintype ι] (D : Law ι) (hk : 0 < k)
    (hn : k ≤ n) (hN : 2*n ≤ N+k) {g : ℝ} (hg : Valid N k g) :
    D.layers.layerSum (approx n k N g) ≤ D.online n k := by
  have hp := tilted_positive D hk hn hN
  obtain ⟨G, hG⟩ := bellman_schedule (tilted D.layers hk hn hN) (by omega : 0 < N) k
  have H := hg.layers hp
  rw [← hG,tilted_sum,tilted_sum] at H
  have target := (D.midpoint_optimum hk hn G.paths G.coverage_lower).2
  have defn : G.lower = fun z => G.finite (z / N) - z*k/(2*N) := rfl
  rw [defn,split_cost] at target
  rw [approx,split_cost]
  apply le_trans _ target
  apply add_le_add le_rfl
  apply le_trans _ H
  apply le_of_eq
  unfold Layers.transformed Layers.layerSum
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

theorem approx_limit (n k : ℕ) (p : ℝ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {g : ℕ → ℝ} {β : ℝ} (hβ : Tendsto (g ∘ s) atTop (𝓝 β)) :
    Tendsto (fun i => approx n k (s i) (g (s i)) p) atTop
      (𝓝 (p*(k:ℝ)/2 + (1-p/2)*β*count k (adjusted n k p))) := by
  let z := adjusted n k p
  have hb := (count_limit k z).comp hs
  have he : Tendsto (fun i => z*k/(2*(s i:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simp only [div_mul_eq_div_div]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  have h := (((hβ.mul hb).sub he).const_mul (1-p/2)).const_add (p*(k:ℝ)/2)
  rw [sub_zero,← mul_assoc] at h
  exact h

theorem subsequence_transfer {ι : Type*} [Fintype ι] (D : Law ι) (hk : 0 < k)
    (hn : k ≤ n) {g : ℕ → ℝ} (hg : ∀ N, k ≤ N → Valid N k (g N))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {β : ℝ}
    (hβ : Tendsto (g ∘ s) atTop (𝓝 β)) :
    D.layers.layerSum (fun p => p*(k:ℝ)/2 + (1-p/2)*β*count k (adjusted n k p))
      ≤ D.online n k := by
  have hlim := tendsto_finsetSum (range D.layers.size)
    (fun r _ => (approx_limit n k (D.layers.prob r) hs hβ).const_mul (D.layers.height r))
  apply le_of_tendsto hlim
  filter_upwards [hs.eventually (eventually_ge_atTop (2*n))] with i hi
  exact finite_transfer D hk hn (by omega) (hg _ (by omega))

/-- The full limiting comparison before any scalar count estimate.
It is valid for an arbitrary user-supplied finite law. -/
theorem limsup_transfer {ι : Type*} [Fintype ι] (D : Law ι) (hk : 0 < k)
    (hn : k ≤ n) {γ : ℕ → ℝ} (hvalid : ∀ N, k ≤ N → Valid N k (γ N))
    (hbox : ∀ N, k ≤ N → γ N ∈ Set.Icc (0:ℝ) 1) :
    D.layers.layerSum (fun p => p*(k:ℝ)/2 +
      (1-p/2)*limsup γ atTop*count k (adjusted n k p)) ≤ D.online n k := by
  have hlo : ∀ᶠ N in atTop, 0 ≤ γ N :=
    (eventually_ge_atTop k).mono (fun N hN => (hbox N hN).1)
  have hhi : ∀ᶠ N in atTop, γ N ≤ 1 :=
    (eventually_ge_atTop k).mono (fun N hN => (hbox N hN).2)
  obtain ⟨s,hβ,hs⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_eventually_le _ hlo) (isBoundedUnder_of_eventually_le hhi)
  exact subsequence_transfer D hk hn hvalid hs hβ

/-- After the scalar estimate this is a guarantee for every finite law.
The coefficient is the limsup of the finite guarantees. -/
theorem limsup_compare (hk : 0 < k) (hn : k ≤ n) {γ : ℕ → ℝ}
    (hvalid : ∀ N, k ≤ N → Valid N k (γ N))
    (hbox : ∀ N, k ≤ N → γ N ∈ Set.Icc (0:ℝ) 1) {η : ℝ}
    (hcounts : ∀ p ∈ Set.Icc (0:ℝ) 1, η * binCount n k p ≤
      p * (k:ℝ) / 2 + (1-p/2) * limsup γ atTop * count k (adjusted n k p)) :
    Valid n k η := by
  intro m D
  apply le_trans _ (limsup_transfer D hk hn hvalid hbox)
  rw [D.prophet_layers]
  unfold Layers.layerSum
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have hr' := mem_range.mp hr
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcounts _ (D.layers.rank r hr'))
    (D.layers.nonneg r hr')

#print axioms Selection.Clock.clock_interpolation
#print axioms Selection.Clock.bellman_schedule
#print axioms Selection.Clock.count_limit
#print axioms Selection.Clock.finite_transfer
#print axioms Selection.Clock.limsup_transfer
#print axioms Selection.Clock.limsup_compare

end Selection.Clock

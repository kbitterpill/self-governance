import LayerAccounting

/-!
# The midpoint guarantee for a finite layered law

The array certifies the actual optimum-on-revelation Bellman value.
The guarantee may use the coverage of a single continuous policy
chosen for this law. Pointwise optimality of that policy across all
rank levels is not assumed.
-/

noncomputable section
open Finset

namespace Selection.Midpoint

/-- Rank in intensity units at which the continuous coverage is tested. -/
def adjusted (n k : ℕ) (p : ℝ) := p * scale n k / (1-p/2)

def transferPayoff (n k : ℕ) (C : ℝ → ℝ) (p : ℝ) : ℝ :=
  p*(k:ℝ)/2 + (1-p/2) * C (adjusted n k p)

namespace Layers

variable (D : Layers)

/-- A sum over the layers of a given law, using any rank payoff curve. -/
def layerSum (f : ℝ → ℝ) := ∑ r ∈ range D.size, D.height r * f (D.prob r)

/-- Coverage on the transformed Poisson instance: multiply each layer's
height by 1-p/2, and transform its rank via adjusted. -/
def transformed (n k : ℕ) (C : ℝ → ℝ) :=
  D.layerSum (fun p => (1-p/2)*C (adjusted n k p))

/-- End-to-end transfer from continuous paths to a finite Bellman
lower bound, using the zero-based manuscript notation. -/
theorem layer_transfer {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (U u : ℕ → ℝ → ℝ)
    (hcont : ∀ j < k, Continuous (U j))
    (hmono : ∀ j < k, Monotone (U j))
    (hbefore : ∀ j < k, ∀ t ≤ (0:ℝ), U j t = 0)
    (hafter : ∀ j < k, ∀ t ≥ (1:ℝ), U j t = U j 1)
    (horder : ∀ j < k, ∀ t, U j t ≤ if j = 0 then 1 else U (j-1) t)
    (hint : ∀ j < k, IntervalIntegrable (u j) MeasureTheory.volume 0 1)
    (hflow : ∀ j < k, ∀ t ∈ Set.Icc (0:ℝ) 1, (∫ s in (0:ℝ)..t, u j s) = U j t)
    (C : ℝ → ℝ) (hC : ∀ z ≥ (0:ℝ), C z ≤ continuousBound k U u z) :
    D.layerSum (transferPayoff n k C) ≤ D.value n k := by
  obtain ⟨A, hA, _, htest⟩ := midpoint_transfer hk hn U u hcont hmono
    hbefore hafter horder hint hflow C hC
  apply D.certificate hn hA
  intro p hp l sw
  exact htest p hp l sw.ordered sw.deadline

/-- Same conclusion from the bundled path data. -/
theorem path_transfer {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (P : Paths k) {C : ℝ → ℝ} (hC : ∀ z ≥ (0:ℝ), C z ≤ P.coverage z) :
    D.layerSum (transferPayoff n k C) ≤ D.value n k := by
  let A := fun i j => P.array (scale n k) i (j+1)
  have hL := scale_pos hk hn
  apply D.certificate (A := A) hn (fun j _ => P.array_zero _ j)
  intro p hp l sw
  have hq : 0 < 1-p/2 := by linarith [hp.2]
  have hz : 0 ≤ adjusted n k p := div_nonneg (mul_nonneg hp.1 hL.le) hq.le
  have ht : test n k A p l = switchValue n k (P.array (scale n k)) p l := by
    unfold test switchValue A
    apply sum_congr rfl
    intro j _
    cases j with
    | zero => simp [P.array_source hL]
    | succ j => simp
  rw [ht]
  exact (add_le_add (le_refl (p*(k:ℝ)/2))
    (mul_le_mul_of_nonneg_left (hC _ hz) hq.le)).trans
    (P.midpoint hk hn hp.1 hp.2 sw)

/-- The scalar comparison and the continuous guarantee are separate
inputs. The continuous guarantee is needed only in aggregate. -/
theorem compare {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (P : Paths k) {C B Q : ℝ → ℝ} {β η : ℝ}
    (hC : ∀ z ≥ (0:ℝ), C z ≤ P.coverage z)
    (hagg : β * D.transformed n k Q ≤ D.transformed n k C)
    (hscalar : ∀ p ∈ Set.Icc (0:ℝ) 1,
      η * B p ≤ p*(k:ℝ)/2 + (1-p/2) * β * Q (adjusted n k p)) :
    η * D.layerSum B ≤ D.value n k := by
  have hb := D.path_transfer hk hn P hC
  apply le_trans _ hb
  have h1 : η * D.layerSum B ≤ D.layerSum (fun p => p*(k:ℝ)/2)
          + β * D.transformed n k Q := by
    unfold transformed layerSum
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have step := mul_le_mul_of_nonneg_left
      (hscalar (D.prob r) (D.rank _ (mem_range.mp hr))) (D.nonneg _ (mem_range.mp hr))
    linarith only [step]
  apply le_trans (h1.trans (add_le_add le_rfl hagg))
  apply le_of_eq
  unfold transformed layerSum transferPayoff
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

end Layers
end Selection.Midpoint

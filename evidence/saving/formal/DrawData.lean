import Benchmark

/-!
The baseline construction below the benchmark, following the restricted
choice approach of Cao and Werning. Keep the ordinary value and current
payoff distinct, including on an interval that is still being extended.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market

structure Draw (P : Market) (D : Set ℝ) (g V : ℝ → ℝ) : Prop where
  inside : ∀ k ∈ D, g k ∈ D
  down : ∀ k ∈ D, g k ≤ k
  recu : ∀ k ∈ D, V k = (P.R*k-g k)^P.d+P.δ*V (g k)
  optimal : ∀ k ∈ D, ∀ y ∈ D, y ≤ k → P.score V k y ≤ P.score V k (g k)
  benchmark : ∀ k ∈ D, P.holdNow k ≤ P.score V k (g k)
  bound : ∀ k ∈ D, 0 ≤ V k ∧ V k ≤ P.ceiling*k^P.d
  right : ∀ k ∈ D, Tendsto V (𝓝[>] k) (𝓝 (V k))

namespace Draw
variable {P : Market} {D : Set ℝ} {g V : ℝ → ℝ}

lemma pay_mono (h : P.Draw D g V) (nn : ∀ k ∈ D, 0 ≤ k) :
    MonotoneOn (fun k => P.score V k (g k)) D := by
  intro k hk t ht hkt
  have hc := (h.down k hk).trans (le_mul_of_one_le_left (nn k hk) P.return_gt.le)
  apply le_trans _ (h.optimal t ht (g k) (h.inside _ hk) ((h.down k hk).trans hkt))
  exact add_le_add_left (Real.rpow_le_rpow (sub_nonneg.mpr hc)
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hkt P.return_pos.le) _) P.d_pos.le) _

lemma act_mono (h : P.Draw D g V) (nn : ∀ k ∈ D, 0 ≤ k) : MonotoneOn g D := by
  intro k hk t ht hkt
  rcases hkt.eq_or_lt with rfl|hkt
  · exact le_rfl
  by_contra! hw
  have hc := (h.down k hk).trans (le_mul_of_one_le_left (nn k hk) P.return_gt.le)
  have a := h.optimal k hk _ (h.inside t ht) (hw.le.trans (h.down k hk))
  have b := h.optimal t ht _ (h.inside k hk) ((h.down k hk).trans hkt.le)
  exact (Extension.strict_up P V hkt hw hc a).not_ge b

lemma val_mono (h : P.Draw D g V) (nn : ∀ k ∈ D, 0 ≤ k) : MonotoneOn V D := by
  intro k hk t ht hkt
  have hle := h.act_mono nn hk ht hkt
  have hr := h.optimal t ht _ (h.inside k hk) ((h.down k hk).trans hkt)
  have hcomp := Real.rpow_le_rpow
    (sub_nonneg.mpr ((h.down t ht).trans (le_mul_of_one_le_left (nn t ht) P.return_gt.le)))
    (sub_le_sub_left hle (P.R*t)) P.d_pos.le
  have hv : V (g k) ≤ V (g t) := by
    apply le_of_mul_le_mul_left _ P.η_pos
    unfold score at hr
    linarith only [hr,hcomp]
  have hp := h.pay_mono nn hk ht hkt
  unfold score at hp
  rw [h.recu _ hk,h.recu _ ht]
  linarith only [hp,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr P.η_lt.le)]

lemma account (h : P.Draw D g V) {k : ℝ} (hk : k ∈ D) :
    P.δ * P.score V k (g k) = P.η*V k + (P.δ-P.η)*(P.R*k-g k)^P.d := by
  rw [h.recu _ hk,score]
  ring

end Draw
end GlobalStrictSaving.Market

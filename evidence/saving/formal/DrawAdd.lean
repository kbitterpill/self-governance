import DrawLimit

/-!
Extending a restricted policy. Every new action stays at or below the
current balance, and every earlier balance keeps its old action and value.
-/
noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Baseline
variable {P : Market} {g V f U : ℝ → ℝ} {t u : ℝ}

def splice (t : ℝ) (V U : ℝ → ℝ) (k : ℝ) := if k < t then V k else U k

structure Extra (P : Market) (t u : ℝ) (V f U : ℝ → ℝ) : Prop where
  budget : ∀ k ∈ Ico t u, f k ∈ Icc P.a k
  recu : ∀ k ∈ Ico t u, U k = (P.R*k-f k)^P.d+P.δ*splice t V U (f k)
  optimal : ∀ k ∈ Ico t u, ∀ y ∈ Icc P.a k,
    P.score (splice t V U) k y ≤ P.score (splice t V U) k (f k)
  bench : ∀ k ∈ Ico t u, P.holdNow k ≤ P.score (splice t V U) k (f k)
  bound : ∀ k ∈ Ico t u, 0 ≤ U k ∧ U k ≤ P.ceiling*k^P.d
  right : ∀ k ∈ Ico t u, Tendsto U (𝓝[>] k) (𝓝 (U k))


lemma join (h : P.Draw (Ico P.a t) g V)
    (ext : Extra P t u V f U) :
    P.Draw (Ico P.a u) (splice t g f) (splice t V U) := by
  have budget (k : ℝ) (hk : k ∈ Ico P.a u) : splice t g f k ∈ Icc P.a k := by
    rcases lt_or_ge k t with ha|ha
    · rw [splice, if_pos ha]
      exact ⟨(h.inside _ ⟨hk.1,ha⟩).1,h.down _ ⟨hk.1,ha⟩⟩
    rw [splice, if_neg ha.not_gt]
    exact ext.budget _ ⟨ha,hk.2⟩
  have choice (k : ℝ) : splice t g f k = if k<t then g k else f k := rfl
  have old (k y : ℝ) (hy : y < t) : P.score (splice t V U) k y = P.score V k y := by
    rw [score, score, splice, if_pos hy]
  refine ⟨fun k hk => ⟨(budget k hk).1,(budget k hk).2.trans_lt hk.2⟩,
    fun k hk => (budget k hk).2,?_,?_,?_,?_,?_⟩
  · intro k hk
    rcases lt_or_ge k t with ha|ha
    · have hc : k ∈ Ico P.a t := ⟨hk.1,ha⟩
      simp only [splice,if_pos ha,if_pos (h.inside _ hc).2]
      exact h.recu k hc
    simpa only [splice,if_neg ha.not_gt] using ext.recu k ⟨ha,hk.2⟩
  · intro k hk y hy hky
    rcases lt_or_ge k t with ha|ha
    · have hc : k ∈ Ico P.a t := ⟨hk.1,ha⟩
      have hu := hky.trans_lt ha
      rw [choice, if_pos ha, old _ _ (h.inside _ hc).2,old _ _ hu]
      exact h.optimal _ hc _ ⟨hy.1,hu⟩ hky
    rw [choice,if_neg ha.not_gt]
    exact ext.optimal _ ⟨ha,hk.2⟩ y ⟨hy.1,hky⟩
  · intro k hk
    rcases lt_or_ge k t with ha|ha
    · have hc : k ∈ Ico P.a t := ⟨hk.1,ha⟩
      rw [choice,if_pos ha,old _ _ (h.inside _ hc).2]
      exact h.benchmark k hc
    rw [choice,if_neg ha.not_gt]
    exact ext.bench k ⟨ha,hk.2⟩
  · intro k hk
    rcases lt_or_ge k t with ha|ha
    · rw [splice,if_pos ha];exact h.bound k ⟨hk.1,ha⟩
    rw [splice,if_neg ha.not_gt];exact ext.bound k ⟨ha,hk.2⟩
  · intro k hk
    rcases lt_or_ge k t with ha|ha
    · change Tendsto _ _ (𝓝 (if k < t then V k else U k))
      rw [if_pos ha]
      refine (h.right k ⟨hk.1,ha⟩).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)] with z hz
      exact (if_pos hz).symm
    change Tendsto _ _ (𝓝 (if k < t then V k else U k))
    rw [if_neg ha.not_gt]
    refine (ext.right k ⟨ha,hk.2⟩).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (if_neg (ha.trans_lt hz).not_gt).symm

end Baseline
end GlobalStrictSaving.Market

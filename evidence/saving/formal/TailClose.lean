import TailNear

/-!
Close an open interval at a positive boundary. Right limits solve all
incentive constraints, including choosing that boundary. The only way
the extension could stop would be a hold with strict saving above it.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Extension
variable {P : Market} {g V : ℝ → ℝ} {b k : ℝ}

def NoHoldBelowGrowth (P : Market) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b) (g : ℝ → ℝ), (P.atFloor b hb.le).Equilibrium g →
    g b = b → ∀ y : ℝ, b ≤ y → g y = y

/-- A right limit of the old values, leaving every old value intact. -/
lemma fill_values (h : P.TailLaw (Ioi b) g V) :
    ∃ Z : ℝ → ℝ, EqOn Z V (Ioi b) ∧
      (∀ k ∈ Ici b, Tendsto Z (𝓝[>] k) (𝓝 (Z k))) ∧
      (∀ k ∈ Ici b, 0 ≤ Z k ∧ Z k ≤ P.ceiling*k^P.d) := by
  have hm : MonotoneOn V (Ioi b) := value_mono h (fun _ hu _ ht => lt_trans hu ht)
  have bd : BddBelow (V '' Ioi b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (h.bound _ hx).1
  let L := sInf (V '' Ioi b)
  have hv : Tendsto V (𝓝[>] b) (𝓝 L) := hm.tendsto_nhdsGT bd
  let Z := fun k : ℝ => if b < k then V k else L
  have hz : EqOn Z V (Ioi b) := fun _ hk => if_pos hk
  have he : Z b = L := if_neg (lt_irrefl b)
  have gt : ∀ᶠ x in 𝓝[>] b, b < x := self_mem_nhdsWithin
  refine ⟨Z,hz,?_,?_⟩
  · intro k hk
    rcases (mem_Ici.mp hk).eq_or_lt with h0|h0
    · subst k;rw [he];exact hv.congr' (gt.mono (fun _ hx => (hz hx).symm))
    rw [hz h0]
    refine (h.right _ h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hz (h0.trans hx)).symm
  · intro k hk
    rcases (mem_Ici.mp hk).eq_or_lt with h0|h0
    · subst k;rw [he]
      have lim : Tendsto (fun x : ℝ => P.ceiling*x^P.d) (𝓝[>] b) (𝓝 (P.ceiling*b^P.d)) :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const (Or.inr P.d_pos.le)).const_mul _
      exact ⟨ge_of_tendsto hv (gt.mono (fun _ hx => (h.bound _ hx).1)),
        le_of_tendsto_of_tendsto hv lim (gt.mono (fun _ hx => (h.bound _ hx).2))⟩
    rw [hz h0]
    exact h.bound _ h0

theorem close (h : P.TailLaw (Ioi b) g V) (hb : 0 < b)
    (spread : NoHoldBelowGrowth P) :
    ∃ j Z : ℝ → ℝ, P.TailLaw (Ici b) j Z ∧ EqOn j g (Ioi b) ∧ EqOn Z V (Ioi b) := by
  obtain ⟨Z,hz,right,bd⟩ := fill_values h
  have mem : b ∈ Ici b := mem_Ici.mpr le_rfl
  have gt : ∀ᶠ x in 𝓝[>] b, b < x := self_mem_nhdsWithin
  have new_opt (k : ℝ) (hk : b < k) : P.Opt (Ici b) Z k (g k) := by
    have hg := hk.trans (h.rise k hk)
    have hc := h.budget k hk
    refine ⟨hg.le,hc,?_⟩
    intro y hy hyk
    have alt (z : ℝ) (ha : b < z) (hf : z ≤ P.R*k) :
        P.score Z k z ≤ P.score Z k (g k) := by
      rw [score,score,hz hg,hz ha]
      exact h.optimal k hk z ha hf
    rcases (mem_Ici.mp hy).eq_or_lt with h0|hp
    · subst y
      have id : Tendsto (fun t : ℝ => t) (𝓝[>] b) (𝓝 b) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hv : Tendsto (P.score Z k) (𝓝[>] b) (𝓝 (P.score Z k b)) :=
        ((tendsto_const_nhds.sub id).rpow_const (Or.inr P.d_pos.le)).add
          ((right _ mem).const_mul _)
      refine le_of_tendsto hv ?_
      filter_upwards [gt,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (hg.trans_le hc))] with z ha hf
      exact alt z ha hf.le
    exact alt y hp hyk
  obtain ⟨y,hy,hv,fy,_⟩ := best_limit right new_opt
  let j := fun k : ℝ => if b < k then g k else y
  have hj : EqOn j g (Ioi b) := fun _ hk => if_pos hk
  have he : j b = y := if_neg (lt_irrefl b)
  have opt (k : ℝ) (hk : b ≤ k) : P.Opt (Ici b) Z k (j k) := by
    rcases hk.eq_or_lt with h0|hp
    · subst k;rw [he];exact fy
    rw [hj hp];exact new_opt k hp
  have recu (k : ℝ) (hk : b ≤ k) :
      Z k = (P.R*k-j k)^P.d+P.δ*Z (j k) := by
    rcases hk.eq_or_lt with h0|hp
    · subst k;rw [he]
      have id : Tendsto (fun t : ℝ => t) (𝓝[>] b) (𝓝 b) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hl := (((id.const_mul P.R).sub hy).rpow_const (Or.inr P.d_pos.le)).add
        (hv.const_mul P.δ)
      refine tendsto_nhds_unique (right b mem) (hl.congr' ?_)
      filter_upwards [gt] with x hx
      rw [hz hx,hz (hx.trans (h.rise _ hx))]
      exact (h.recu _ hx).symm
    rw [hz hp,hj hp,hz (hp.trans (h.rise _ hp))]
    exact h.recu _ hp
  have eqm : (P.atFloor b hb.le).Equilibrium j := by
    apply as_equilibrium (V:=Z)
    · exact fun k hk => ⟨(opt k hk).mem,(opt k hk).cost⟩
    · exact recu
    · exact bd
    · exact fun k hk => (opt k hk).win
  have grows (k : ℝ) (hk : b ≤ k) : k < j k := by
    rcases hk.eq_or_lt with h0|hp
    · subst k
      refine lt_of_le_of_ne (mem_Ici.mp (opt b le_rfl).mem) ?_
      intro hh
      have hlarge : b < b+1 := lt_add_one _
      have ha := spread b hb j eqm hh.symm _ hlarge.le
      rw [hj hlarge] at ha
      exact (h.rise _ hlarge).ne' ha
    rw [hj hp];exact h.rise _ hp
  exact ⟨j,Z,⟨grows,fun k hk => (opt k hk).cost,recu,fun k hk => (opt k hk).win,bd,right⟩,hj,hz⟩

#print axioms close
end Extension
end GlobalStrictSaving.Market

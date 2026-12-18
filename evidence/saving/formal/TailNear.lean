import TailValue

/-!
Protection of an incumbent equilibrium at a positive boundary. A target
chosen in the old domain might consume every unit of resources there.
The proof does not assume that this action remains affordable just below it.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Extension
variable {P : Market} {g V f : ℝ → ℝ} {b k : ℝ}

def short (P : Market) (b k : ℝ) : Prop := 0 < k ∧ k < b ∧ b ≤ P.R*k

lemma below (P : Market) (hb : 0 < b) : ∀ᶠ k in 𝓝[<] b, short P b k := by
  have h := lt_mul_of_one_lt_left hb P.return_gt
  have later : ∀ᶠ k in 𝓝 b, b < P.R*k :=
    (tendsto_id.const_mul P.R).eventually (lt_mem_nhds h)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hb),
    eventually_nhdsWithin_of_eventually_nhds later] with k hk a c
  exact ⟨a,hk,c.le⟩

lemma old_choice (h : P.TailLaw (Ici b) g V) (hk : b ≤ k) :
    P.Opt (Ici b) V k (g k) :=
  ⟨hk.trans (h.rise _ hk).le,h.budget _ hk,h.optimal _ hk⟩

lemma return_gap (P : Market) (V g : ℝ → ℝ) (k : ℝ) :
    returned P V g k = P.score V k (g k)+(P.δ-P.η)*V (g k) := by
  unfold returned score
  ring

lemma below_control (h : P.TailLaw (Ici b) g V)
    (hf : ∀ k, b ≤ P.R*k → P.Opt (Ici b) V k (f k))
    (hk : short P b k) :
    returned P V f k ≤ V b ∧
      returned P V f k ≤ P.score V k (f k)+(P.δ-P.η)*V (g b) := by
  have hb : b ∈ Ici b := mem_Ici.mpr le_rfl
  have old := old_choice h le_rfl
  have opt := hf _ hk.2.2
  have hm : MonotoneOn V (Ici b) := value_mono h (fun _ hu _ hut => le_trans hu hut.le)
  have order := ordered opt old hk.2.1
  constructor
  · rw [h.recu _ hb]
    exact value_order opt old hk.2.1
  rw [return_gap]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hm opt.mem old.mem order)
    (sub_nonneg.mpr P.η_lt.le)) _


/-- Either the best old target beats the boundary target on a whole
left neighborhood, or every continuation just below the boundary is
bounded strictly away from its value there. -/
lemma separate (h : P.TailLaw (Ici b) g V) (hb : 0 < b)
    (hf : ∀ k, b ≤ P.R*k → P.Opt (Ici b) V k (f k)) :
    ∃ k U : ℝ, short P b k ∧
      (P.R*b-b)^P.d+P.η*U < P.score V k (f k) ∧
      ∀ y : ℝ, short P b y → returned P V f y ≤ U := by
  have mem : b ∈ Ici b := mem_Ici.mpr le_rfl
  have old := old_choice h le_rfl
  by_cases hh : ∃ k : ℝ, short P b k ∧ P.score V b b < P.score V k (f k)
  · obtain ⟨u,hu,hi⟩ := hh
    exact ⟨u,V b,hu,hi,fun _ hy => (below_control h hf hy).1⟩
  have cap (k : ℝ) (hk : short P b k) : P.score V k (f k) ≤ P.score V b b :=
    le_of_not_gt fun he => hh ⟨k,hk,he⟩
  have bfeas := (h.rise _ mem).le.trans (h.budget _ mem)
  have existsU : ∃ U : ℝ, U < V b ∧ ∀ y : ℝ, short P b y → returned P V f y ≤ U := by
    rcases (old.win b mem bfeas).eq_or_lt with tie|slack
    · have hold : P.Opt (Ici b) V b b := ⟨mem,bfeas,fun y hy hc =>
        (old.win y hy hc).trans_eq tie.symm⟩
      refine ⟨(P.R*b-b)^P.d+P.δ*V b,strict_value h,?_⟩
      intro y hy
      have a := hf y hy.2.2
      exact value_order a hold hy.2.1
    · refine ⟨P.score V b b + (P.δ-P.η)*V (g b),?_,?_⟩
      · have hr : V b = returned P V g b := h.recu _ mem
        conv_rhs => rw [hr,return_gap]
        exact add_lt_add_left slack _
      intro y hy
      exact (below_control h hf hy).2.trans (add_le_add_left (cap y hy) _)
  obtain ⟨U,hU,bd⟩ := existsU
  have cont : Continuous (fun k : ℝ => P.score V k b) :=
    ((Real.continuous_rpow_const P.d_pos.le).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
  have hs : (P.R*b-b)^P.d+P.η*U < P.score V b b :=
    add_lt_add_right (mul_lt_mul_of_pos_left hU P.η_pos) _
  have good : ∀ᶠ k in 𝓝[<] b, (P.R*b-b)^P.d+P.η*U < P.score V k b :=
    eventually_nhdsWithin_of_eventually_nhds (cont.continuousAt.eventually (lt_mem_nhds hs))
  obtain ⟨k,hk,hwin⟩ := ((below P hb).and good).exists
  exact ⟨k,U,hk,hwin.trans_le ((hf k hk.2.2).win _ mem hk.2.2),bd⟩


/-- Any right-continuous value on a strictly rising terminal interval
can be preserved on a slightly larger interval. -/
theorem down_step (h : P.TailLaw (Ici b) g V) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ ∃ g' V' : ℝ → ℝ, P.TailLaw (Ioi a) g' V' ∧
      EqOn g' g (Ici b) ∧ EqOn V' V (Ici b) := by
  have hm : MonotoneOn V (Ici b) := value_mono h (fun _ hu _ hut => le_trans hu hut.le)
  obtain ⟨f,hf,hr⟩ := select P hm h.right
  obtain ⟨u,U,hu,gap,cap⟩ := separate h hb hf
  have cont : Continuous (fun y : ℝ => (P.R*b-y)^P.d + P.η*U) :=
    ((Real.continuous_rpow_const P.d_pos.le).comp (continuous_const.sub continuous_id)).add
      continuous_const
  have left : ∀ᶠ a in 𝓝[<] b, u < a ∧ (P.R*b-a)^P.d + P.η*U < P.score V u (f u) :=
    eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds hu.2.1).and
      (cont.continuousAt.eventually (gt_mem_nhds gap)))
  obtain ⟨a,ha,hu',hgood⟩ := ((below P hb).and left).exists
  let j := fun k : ℝ => if b ≤ k then g k else f k
  let Z := fun k : ℝ => if b ≤ k then V k else returned P V f k
  have eqj : EqOn j g (Ici b) := fun _ h => if_pos h
  have eqZ : EqOn Z V (Ici b) := fun _ h => if_pos h
  refine ⟨a,ha.1,ha.2.1,j,Z,?_,eqj,eqZ⟩
  have reach {k : ℝ} (hk : a < k) : b ≤ P.R*k :=
    ha.2.2.trans (mul_le_mul_of_nonneg_left hk.le P.return_pos.le)
  have opt (k : ℝ) (hk : a < k) : P.Opt (Ici b) V k (j k) := by
    dsimp [j]
    split
    · exact old_choice h ‹_›
    exact hf k (reach hk)
  have ret (k : ℝ) (hk : a < k) : Z k = (P.R*k-j k)^P.d+P.δ*Z (j k) := by
    rw [eqZ (opt k hk).mem]
    dsimp [Z,j]
    split
    · exact h.recu _ ‹_›
    rfl
  have sc (k y : ℝ) (hy : b ≤ y) : P.score Z k y = P.score V k y := by
    rw [score,score,eqZ hy]
  have dominated (k : ℝ) (hk : a < k) (hkb : k ≤ b)
      (y : ℝ) (hy : a < y) (hyb : y < b) (hc : y ≤ P.R*k) :
      P.score Z k y ≤ P.score Z k (j k) := by
    have ht : Z y ≤ U := by
      dsimp [Z]
      rw [if_neg hyb.not_ge]
      exact cap y ⟨ha.1.trans hy,hyb,reach hy⟩
    have half := Real.rpow_le_rpow (sub_nonneg.mpr hc)
      (sub_le_sub (mul_le_mul_of_nonneg_left hkb P.return_pos.le) hy.le) P.d_pos.le
    have score1 := add_le_add half (mul_le_mul_of_nonneg_left ht P.η_pos.le)
    rw [sc _ _ (opt _ hk).mem]
    exact score1.trans (hgood.le.trans
      (payoff_order (hf _ hu.2.2) (opt _ hk) (hu'.trans hk).le))
  have mem : b ∈ Ici b := mem_Ici.mpr le_rfl
  refine ⟨?_,fun k hk => (opt _ hk).cost,ret,?_,?_,?_⟩
  · intro k hk
    rcases le_or_gt b k with he|he
    · rw [eqj he];exact h.rise _ he
    exact he.trans_le (opt _ hk).mem
  · intro k hk y hy hc
    rcases le_or_gt b y with he|hyb
    · rw [sc _ _ he,sc _ _ (opt _ hk).mem]
      exact (opt _ hk).win _ he hc
    rcases le_or_gt k b with hkb|hbk
    · exact dominated _ hk hkb _ hy hyb hc
    have hbb := opt b ha.2.1
    have hbc := (old_choice h le_rfl).cost
    have hj : b < j b := by rw [eqj mem];exact h.rise _ mem
    have ht := dominated _ ha.2.1 le_rfl _ hy hyb (hyb.le.trans (hj.le.trans hbb.cost))
    have hx := strict_up P Z hbk (hyb.trans hj) hbb.cost ht
    apply hx.le.trans
    rw [sc _ _ hbb.mem,sc _ _ (opt _ hk).mem]
    exact (opt _ hk).win _ hbb.mem (hbb.cost.trans (mul_le_mul_of_nonneg_left hbk.le P.return_pos.le))
  · intro k hk
    have hoy := opt k hk
    have hy : b ≤ j k := hoy.mem
    rw [ret k hk,eqZ hoy.mem]
    exact initial_cap P (ha.1.trans hk).le (hb.le.trans hy) hoy.cost (h.bound _ hy)
  · intro k hk
    rcases le_or_gt b k with ho|hl
    · rw [eqZ ho]
      refine (h.right _ ho).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (eqZ (ho.trans (mem_Ioi.mp hy).le)).symm
    dsimp [Z]
    rw [if_neg hl.not_ge]
    refine (hr k (reach hk)).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hl)] with y hy
    exact (if_neg hy.not_ge).symm

#print axioms down_step
end Extension
end GlobalStrictSaving.Market

import BlockData

/-!
From a block repeated at all integer powers to an equilibrium in the
original game. Restriction to any nonnegative floor preserves each chosen
action because it raises wealth. The constructed value is the actual sum.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace Repeated
variable {P : Market} {x : ℝ} {a F g W : ℝ → ℝ}

def index (x k : ℝ) : ℤ := ⌊Real.log k / Real.log x⌋

lemma index_bounds (hx : 1 < x) {k : ℝ} (hk : 0 < k) (n : ℤ) :
    index x k = n ↔ x^n ≤ k ∧ k < x^n * x := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hn := zpow_pos hx0 n
  rw [index, Int.floor_eq_iff, le_div_iff₀ hl, div_lt_iff₀ hl,
    ← Real.log_le_log_iff hn hk, ← Real.log_lt_log_iff hk (mul_pos hn hx0),
    Real.log_mul hn.ne' hx0.ne', Real.log_zpow, add_mul, one_mul]

lemma covers (hx : 1 < x) (k : ℝ) (hk : 0 < k) :
    ∃ n : ℤ, ∃ v ∈ Ico (1:ℝ) x, k = x^n*v := by
  let n := index x k
  have hn := zpow_pos (zero_lt_one.trans hx) n
  have he := (index_bounds hx hk n).mp rfl
  refine ⟨n,k/x^n,⟨(one_le_div hn).mpr he.1,(div_lt_iff₀ hn).mpr ?_⟩,?_⟩
  · rw [mul_comm]; exact he.2
  · exact (mul_div_cancel₀ k hn.ne').symm

lemma index_of (hx : 1 < x) {k : ℝ} (hk : k ∈ Ico 1 x) (n : ℤ) :
    index x (x^n*k) = n := by
  have hn := zpow_pos (zero_lt_one.trans hx) n
  apply (index_bounds hx (mul_pos hn (zero_lt_one.trans_le hk.1)) n).mpr
  exact ⟨le_mul_of_one_le_right hn.le hk.1,mul_lt_mul_of_pos_left hk.2 hn⟩

lemma construct (h : P.Block x a F) :
    ∃ g W, P.Grid x a F g W ∧ g 0 = 0 ∧ W 0 = 0 := by
  let G := fun k : ℝ =>
    if 0 < k then x^(index x k)*(x*a ((k/x^(index x k))/x)) else 0
  let U := fun k : ℝ =>
    if 0 < k then (x^(index x k))^P.d*F (k/x^(index x k)) else 0
  refine ⟨G,U,⟨?_,?_⟩, by simp [G], by simp [U]⟩
  · intro n k hk
    have hn := zpow_pos (zero_lt_one.trans h.gt) n
    dsimp [G]
    rw [if_pos (mul_pos hn (zero_lt_one.trans_le hk.1)), index_of h.gt hk,
      mul_div_cancel_left₀ _ hn.ne']
  · intro n k hk
    have hn := zpow_pos (zero_lt_one.trans h.gt) n
    dsimp [U]
    rw [if_pos (mul_pos hn (zero_lt_one.trans_le hk.1)), index_of h.gt hk,
      mul_div_cancel_left₀ _ hn.ne']

lemma rescale (hx : 1 < x) {k : ℝ} (hk : k ∈ Ico 1 x) : k/x ∈ Icc (1/x) 1 :=
  ⟨div_le_div_of_nonneg_right hk.1 (zero_le_one.trans hx.le),
   (div_le_one (zero_lt_one.trans hx)).mpr hk.2.le⟩

lemma local_bounds (h : P.Block x a F) {k : ℝ} (hk : k ∈ Ico 1 x) :
    k < x*a (k/x) ∧ x*a (k/x) ≤ P.R*k := by
  have hx := zero_lt_one.trans h.gt
  have hw := rescale h.gt hk
  refine ⟨hk.2.trans_le (le_mul_of_one_le_right hx.le (h.mem _ hw).1),?_⟩
  calc
    _ ≤ x*(P.R*(k/x)) := mul_le_mul_of_nonneg_left (h.affordable _ hw) hx.le
    _ = P.R*k := by rw [mul_left_comm, mul_div_cancel₀ _ hx.ne']

lemma state_bounds (h : P.Block x a F) (s : P.Grid x a F g W)
    {k : ℝ} (hk : 0 < k) : k < g k ∧ g k ≤ P.R*k := by
  obtain ⟨n,v,hv,rfl⟩ := covers h.gt k hk
  have hn := zpow_pos (zero_lt_one.trans h.gt) n
  have hb := local_bounds h hv
  rw [s.choose _ _ hv, mul_left_comm P.R]
  exact ⟨mul_lt_mul_of_pos_left hb.1 hn, mul_le_mul_of_nonneg_left hb.2 hn.le⟩

lemma feasible (h : P.Block x a F) (s : P.Grid x a F g W) (hz : g 0 = 0) :
    P.Feasible g := by
  intro k hk
  rcases (P.floor_nonneg.trans hk).eq_or_lt with h0|hp
  · subst k; rw [hz,mul_zero]; exact ⟨hk,le_rfl⟩
  have hb := state_bounds h s hp
  exact ⟨hk.trans hb.1.le,hb.2⟩

lemma accounting (h : P.Block x a F) (s : P.Grid x a F g W)
    {k : ℝ} (hk : 0 < k) : W k = P.flow g k + P.δ * W (g k) := by
  obtain ⟨n,v,hv,rfl⟩ := covers h.gt k hk
  have hx := zero_lt_one.trans h.gt
  have hn := zpow_pos hx n
  have hc := sub_nonneg.mpr (local_bounds h hv).2
  have hm := h.mem _ (rescale h.gt hv)
  have he := s.value (n+1) _ hm
  rw [zpow_add_one₀ hx.ne', mul_assoc, Real.mul_rpow hn.le hx.le] at he
  rw [flow, s.value n v hv,s.choose n v hv,he,h.recursion _ hv,
    mul_left_comm P.R,← mul_sub,Real.mul_rpow hn.le hc]
  ring

lemma bound (h : P.Block x a F) (s : P.Grid x a F g W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k → |W k| ≤ C*k^P.d := by
  obtain ⟨C,hC⟩ := h.bounded
  have hC0 := (abs_nonneg _).trans (hC 1 ⟨le_rfl,h.gt⟩)
  refine ⟨C,hC0,fun k hk => ?_⟩
  obtain ⟨n,v,hv,rfl⟩ := covers h.gt k hk
  have hn := zpow_pos (zero_lt_one.trans h.gt) n
  rw [s.value _ _ hv, abs_mul,abs_of_nonneg (Real.rpow_nonneg hn.le P.d),mul_comm]
  exact mul_le_mul (hC _ hv)
    (Real.rpow_le_rpow hn.le (le_mul_of_one_le_right hn.le hv.1) P.d_pos.le)
    (Real.rpow_nonneg hn.le P.d) hC0

/-- The local value agrees at every state with the actual discounted sum.
Compare the two recursions and let the date of the residual grow. -/
lemma actual (h : P.Block x a F) (s : P.Grid x a F g W)
    (hz : g 0 = 0) (hwz : W 0 = 0) {k : ℝ} (hk : P.a ≤ k) :
    W k = P.V g k := by
  have hg := feasible h s hz
  obtain ⟨C,hC,hw⟩ := bound h s
  have val (t : ℝ) (ht : P.a ≤ t) : |W t| ≤ C*t^P.d := by
    rcases (P.floor_nonneg.trans ht).eq_or_lt with h0|hp
    · subst t; simp [hwz,Real.zero_rpow P.d_pos.ne']
    exact hw t hp
  have recu (t : ℝ) (ht : P.a ≤ t) : W t = P.flow g t + P.δ*W (g t) := by
    rcases (P.floor_nonneg.trans ht).eq_or_lt with h0|hp
    · subst t; simp [flow,hz,hwz,Real.zero_rpow P.d_pos.ne']
    exact accounting h s hp
  have diff (t : ℝ) (ht : P.a ≤ t) :
      |W t - P.V g t| ≤ (C+P.ceiling)*t^P.d := by
    rw [add_mul]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hg.V_nonneg ht)]
    exact add_le_add (val _ ht) (hg.V_le ht)
  have recn (n : ℕ) :
      W k - P.V g k = P.δ^n * (W (g^[n] k) - P.V g (g^[n] k)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih,Function.iterate_succ_apply',pow_succ]
      have ht := (hg.path hk n).1
      rw [recu _ ht,hg.recursion ht]
      ring
  have upper (n : ℕ) :
      |W k - P.V g k| ≤ (P.δ*P.R^P.d)^n*((C+P.ceiling)*k^P.d) := by
    rw [recn n,abs_mul,abs_of_nonneg (pow_nonneg P.delta_pos.le _)]
    have ht := hg.path hk n
    have hk0 := P.floor_nonneg.trans hk
    have powle := Real.rpow_le_rpow (P.floor_nonneg.trans ht.1) ht.2 P.d_pos.le
    have hcoef := add_nonneg hC P.ceiling_pos.le
    calc
      _ ≤ P.δ^n*((C+P.ceiling)*(P.R^n*k)^P.d) :=
        mul_le_mul_of_nonneg_left ((diff _ ht.1).trans (mul_le_mul_of_nonneg_left powle hcoef))
          (pow_nonneg P.delta_pos.le _)
      _ = _ := by
        rw [Real.mul_rpow (pow_nonneg P.return_pos.le _) hk0,
          ← Real.rpow_pow_comm P.return_pos.le, mul_pow]
        ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg P.delta_pos.le (Real.rpow_nonneg P.return_pos.le P.d)) P.finite).mul_const
      ((C+P.ceiling)*k^P.d)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall upper)))

/-- Positive alternatives suffice even at a zero floor. -/
lemma all_actions (hg : P.Feasible g) {k : ℝ} (hk : P.a ≤ k)
    (best : ∀ y : ℝ, P.a ≤ y → 0 < y → y ≤ P.R*k →
       P.score (P.V g) k y ≤ P.score (P.V g) k (g k)) :
    ∀ y : ℝ, P.a ≤ y → y ≤ P.R*k → P.score (P.V g) k y ≤ P.score (P.V g) k (g k) := by
  intro y hy hyk
  rcases (P.floor_nonneg.trans hy).eq_or_lt with hz|hp
  · subst y
    rcases (P.floor_nonneg.trans hk).eq_or_lt with h0|hp
    · subst k
      have h1 := hg _ hk
      rw [mul_zero] at h1
      rw [le_antisymm h1.2 (P.floor_nonneg.trans h1.1)]
    have hv := hg.V_le hy
    rw [Real.zero_rpow P.d_pos.ne', mul_zero] at hv
    have hlim : Tendsto (fun v : ℝ => (P.R*k-v)^P.d) (𝓝[>] (0:ℝ)) (𝓝 ((P.R*k-0)^P.d)) :=
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).rpow_const
        (Or.inr P.d_pos.le)
    have hpos := mul_pos P.return_pos hp
    refine le_trans (b := (P.R*k-0)^P.d) ?_ (le_of_tendsto hlim ?_)
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos P.η_pos.le hv)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hpos)] with v hv1 hv2
    have hv0 : 0 < v := hv1
    have hvf := hy.trans hv0.le
    exact (le_add_of_nonneg_right (mul_nonneg P.η_pos.le (hg.V_nonneg hvf))).trans
      (best v hvf hv0 hv2.le)
  exact best _ hy hp hyk

/-- Local accounting and the comparisons on all positive action cells imply
the full original equilibrium condition, including any wealth floor. -/
theorem realize (h : P.Block x a F)
    (price : ∀ g W, P.Grid x a F g W →
      ∀ k y : ℝ, 0 < k → 0 < y → y ≤ P.R*k → P.score W k y ≤ P.score W k (g k)) :
    ∃ g : ℝ → ℝ, P.Equilibrium g ∧ ∀ k : ℝ, 0 < k → k < g k := by
  obtain ⟨g,W,s,hz,hwz⟩ := construct h
  have hg := feasible h s hz
  refine ⟨g,⟨hg,?_⟩,fun k hk => (state_bounds h s hk).1⟩
  intro k hk y hy hyk
  rw [P.actual_eq, P.actual_eq]
  unfold utility
  rw [← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div]
  apply (div_le_div_iff_of_pos_right P.d_pos).mpr
  refine all_actions hg hk ?_ _ hy hyk
  intro t ht hp htk
  have hkp : 0 < k := pos_of_mul_pos_right (hp.trans_le htk) P.return_pos.le
  have hb := price g W s k t hkp hp htk
  rw [score,score,actual h s hz hwz ht,actual h s hz hwz (hg _ hk).1] at hb
  exact hb

#print axioms realize

end Repeated
end GlobalStrictSaving.Market

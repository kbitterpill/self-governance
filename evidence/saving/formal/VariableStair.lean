import TailData

/-!
The upper staircase with changing growth factors, at balances at least
one. The policy jumps at r(n), with the cell to its right determining
the value there. The local tangent and increasing-differences lemmas
are the private comparisons from BlockOptimal and BlockOrder.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace VariableStair

variable {P : Market} {m : ℝ} {r x : ℕ → ℝ} {V : ℝ → ℝ}

/-- Moving a fixed distance right raises concave utility by less when
starting farther to the right. This includes zero consumption. -/
private lemma increment (P : Market) {z u v : ℝ}
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    z^P.d + (z+u+v)^P.d ≤ (z+u)^P.d + (z+v)^P.d := by
  by_cases he : u + v = 0
  · have hu0 : u = 0 := by linarith
    simp [hu0]
  have hs : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm he)
  let s := u/(u+v)
  let t := v/(u+v)
  have hst : s+t=1 := by unfold s t; field_simp
  have hs0 : 0 ≤ s := div_nonneg hu hs.le
  have ht0 : 0 ≤ t := div_nonneg hv hs.le
  have hm : 0 ≤ z+u+v := add_nonneg (add_nonneg hz hu) hv
  have h₁ : s*z+t*(z+u+v)=z+v := by unfold s t; field_simp; ring
  have h₂ : t*z+s*(z+u+v)=z+u := by unfold s t; field_simp; ring
  have hc := (Real.concaveOn_rpow P.d_pos.le P.d_lt.le).2
    (show z ∈ Ici (0:ℝ) from hz) (show z+u+v ∈ Ici (0:ℝ) from hm)
  have hc₁ := hc hs0 ht0 hst
  have hc₂ := hc ht0 hs0 (by rw [add_comm, hst])
  simp only [smul_eq_mul, h₁, h₂] at hc₁ hc₂
  calc
    _ = (s+t)*(z^P.d+(z+u+v)^P.d) := by rw [hst, one_mul]
    _ ≤ _ := by linarith only [hc₁, hc₂]

/-- The advantage of a larger saving action is nondecreasing in wealth. -/
private lemma crossing {k l s t : ℝ} (hkl : k ≤ l) (hst : s ≤ t)
    (ht : t ≤ P.R*k) (W : ℝ → ℝ) :
    P.score W k t - P.score W k s ≤ P.score W l t - P.score W l s := by
  have h := increment P (sub_nonneg.mpr ht) (sub_nonneg.mpr hst)
    (mul_nonneg P.return_pos.le (sub_nonneg.mpr hkl))
  rw [show P.R*k-t+(t-s)+P.R*(l-k)=P.R*l-s by ring,
      show P.R*k-t+(t-s)=P.R*k-s by ring,
      show P.R*k-t+P.R*(l-k)=P.R*l-t by ring] at h
  unfold score
  linarith only [h]

/-- The tangent bound follows from weighted AM-GM. -/
private lemma block_tangent (P : Market) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ P.d ≤ a ^ P.d + P.d * a ^ (-P.γ) * (b-a) := by
  have hd : P.d + P.γ = 1 := sub_add_cancel _ _
  have h₁ := Real.geom_mean_le_arith_mean2_weighted
    P.d_pos.le P.gamma_pos.le hb ha.le hd
  have h₂ : a ^ P.d = a ^ (-P.γ) * a := by
    calc
      _ = a ^ (-P.γ + 1) := by rw [show P.d = -P.γ + 1 by linarith]
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  calc
    _ = b ^ P.d * a ^ P.γ * a ^ (-P.γ) := by
      rw [mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (P.d * b + P.γ * a) * a ^ (-P.γ) :=
      mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos ha _).le
    _ = _ := by rw [h₂, show P.γ = 1-P.d by linarith]; ring

/-- If the derivative at the reference action has nonpositive product
with the proposed move, the two concave terms cannot gain in total. -/
private lemma block_pair (P : Market) {a b a' b' c r t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (ea : a' - a = -t) (eb : b' - b = r*t)
    (h : (c*r*b^(-P.γ)-a^(-P.γ))*t ≤ 0) :
    a'^P.d + c*b'^P.d ≤ a^P.d + c*b^P.d := by
  have A := block_tangent P ha ha'
  have B := block_tangent P hb hb'
  rw [ea] at A
  rw [eb] at B
  linarith only [A, mul_le_mul_of_nonneg_left B hc, mul_nonpos_of_nonneg_of_nonpos P.d_pos.le h]


/-- The value assigned to the start of a cell. -/
private def anchor (P : Market) (r x : ℕ → ℝ) (n : ℕ) :=
  (r n)^P.d * P.startValue (x n)

/-- On each cell the policy leaves the entire next checkpoint. -/
private def branch (P : Market) (r x : ℕ → ℝ) (n : ℕ) (k : ℝ) :=
  (P.R*k-r (n+1))^P.d + P.δ*anchor P r x (n+1)

private def Matches (P : Market) (r x : ℕ → ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ n, ∀ k ∈ Ico (r n) (r (n+1)), V k = branch P r x n k

private lemma cover (h : P.Steps m r x) {k : ℝ} (hk : 1 ≤ k) :
    ∃ n, k ∈ Ico (r n) (r (n+1)) := by
  have hu := Nat.find_spec (h.reaches k)
  cases he : Nat.find (h.reaches k) with
  | zero =>
    rw [he, h.base] at hu
    exact (hk.not_gt hu).elim
  | succ n =>
    rw [he] at hu
    refine ⟨n, le_of_not_gt (Nat.find_min (h.reaches k) ?_), hu⟩
    rw [he]
    exact Nat.lt_succ_self _

private lemma affordable (hm : 0 < m) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (n : ℕ) : r (n+1) < P.R*r n := by
  have hx : x n < P.R := (h.le n).trans_lt (sub_lt_self _ (mul_pos hm P.B_pos))
  rw [h.next n, mul_comm]
  exact mul_lt_mul_of_pos_right hx (hr n)

/-- Scale a checkpoint consumption and the next checkpoint value. -/
private lemma scale (hm : 0 < m) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (n : ℕ) (b : ℝ) :
    (P.R*r n-r (n+1))^P.d + b*anchor P r x (n+1) =
    (r n)^P.d*((P.R-x n)^P.d + b*(x n)^P.d*P.startValue (x (n+1))) := by
  have hx : x n < P.R := (h.le n).trans_lt (sub_lt_self _ (mul_pos hm P.B_pos))
  have hxp := zero_lt_one.trans (h.gt n)
  unfold anchor
  rw [h.next n, show P.R*r n-r n*x n=r n*(P.R-x n) by ring,
      Real.mul_rpow (hr n).le (sub_nonneg.mpr hx.le), Real.mul_rpow (hr n).le hxp.le]
  ring

private lemma start (hm : 0 < m) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (hs : StrictMono r) (v : Matches P r x V) (n : ℕ) :
    V (r n) = anchor P r x n := by
  rw [v n (r n) ⟨le_rfl, hs (Nat.lt_succ_self n)⟩]
  unfold branch
  rw [scale hm h hr n, ← h.recu n]
  rfl

private lemma tied (hm : 0 < m) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (hs : StrictMono r) (v : Matches P r x V) (n : ℕ) :
    P.score V (r n) (r (n+1)) = P.score V (r n) (r n) := by
  unfold score
  rw [start hm h hr hs v (n+1), start hm h hr hs v n, scale hm h hr n, h.tie n,
    P.hold_eq, Real.mul_rpow P.B_pos.le (hr n).le]
  unfold anchor
  ring

/-- A partial move between two checkpoints consumes less now and more
next period. At the lower checkpoint the marginal trade is unfavorable,
so no partial move improves on staying at that checkpoint. -/
private lemma local_bound (hm : 0 < m) (hp : m^P.γ = P.η*P.R) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (hs : StrictMono r) (v : Matches P r x V) (n : ℕ)
    {y : ℝ} (hy : y ∈ Icc (r n) (r (n+1))) :
    P.score V (r n) y ≤ P.score V (r n) (r n) := by
  rcases hy.2.eq_or_lt with rfl | hlt
  · exact (tied hm h hr hs v n).le
  have ha : 0 < P.R*r n-r n := by rw [P.hold_eq]; exact mul_pos P.B_pos (hr n)
  have hb : m*(P.R*r n-r n) ≤ P.R*r n-r (n+1) := by
    rw [P.hold_eq, h.next n]
    linarith only [mul_le_mul_of_nonneg_left (h.le n) (hr n).le]
  have hb0 := (mul_pos hm ha).trans_le hb
  have hcost : P.η*P.R*(P.R*r n-r (n+1))^(-P.γ) ≤ (P.R*r n-r n)^(-P.γ) := by
    have hl := Real.rpow_le_rpow_of_nonpos (mul_pos hm ha) hb
      (neg_nonpos.mpr P.gamma_pos.le)
    have hu := mul_le_mul_of_nonneg_left hl (mul_pos P.η_pos P.return_pos).le
    rw [Real.mul_rpow hm.le ha.le, ← mul_assoc, ← hp,
        ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero, one_mul, hp] at hu
    exact hu
  have ha' := sub_nonneg.mpr (hlt.trans (affordable hm h hr n)).le
  have hb' := hb0.le.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hy.1 P.return_pos.le) (r (n+1)))
  have hmove := block_pair P ha hb0 P.η_pos.le ha' hb' (by ring) (by ring)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcost) (sub_nonneg.mpr hy.1))
  unfold score
  rw [v n y ⟨hy.1, hlt⟩, v n (r n) ⟨le_rfl, hs (Nat.lt_succ_self n)⟩]
  unfold branch
  linarith only [hmove]

/-- At any wealth inside cell n, the preferred endpoint in cell i is
the upper one if i ≤ n and the lower one otherwise. Induct outwards
from n, checking affordability at each move back toward the center. -/
private lemma optimal (hm : 0 < m) (hp : m^P.γ = P.η*P.R) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (hs : StrictMono r) (v : Matches P r x V) (n : ℕ)
    {k y : ℝ} (hk : k ∈ Ico (r n) (r (n+1))) (hy : 1 ≤ y) (hyf : y ≤ P.R*k) :
    P.score V k y ≤ P.score V k (r (n+1)) := by
  have hbudget := (affordable hm h hr n).le.trans
    (mul_le_mul_of_nonneg_left hk.1 P.return_pos.le)
  have up (i : ℕ) (hi : i ≤ n) (z : ℝ) (hz : z ∈ Icc (r i) (r (i+1))) :
      P.score V k z ≤ P.score V k (r (i+1)) := by
    have hbase : r i ≤ k := (hs.monotone hi).trans hk.1
    have better := (local_bound hm hp h hr hs v i hz).trans (tied hm h hr hs v i).ge
    have cross := crossing hbase hz.2 (affordable hm h hr i).le V
    exact sub_nonneg.mp ((sub_nonneg.mpr better).trans cross)
  have down (i : ℕ) (hi : n+1 ≤ i) (z : ℝ) (hz : z ∈ Icc (r i) (r (i+1)))
      (hf : z ≤ P.R*k) : P.score V k z ≤ P.score V k (r i) := by
    have hbase : k ≤ r i := hk.2.le.trans (hs.monotone hi)
    have cross := crossing hbase hz.1 hf V
    exact sub_nonpos.mp (cross.trans (sub_nonpos.mpr (local_bound hm hp h hr hs v i hz)))
  let Good (i : ℕ) : Prop :=
    ∀ z ∈ Icc (r i) (r (i+1)), z ≤ P.R*k → P.score V k z ≤ P.score V k (r (n+1))
  have mid : Good n := fun z hz _ => up n le_rfl z hz
  have all (j : ℕ) : Good j := by
    rcases le_total j n with hj | hj
    · refine Nat.decreasingInduction' (P := Good) ?_ hj mid
      intro i hi _ ih z hz _
      have hf := (hs.monotone (by omega : i+1 ≤ n+1)).trans hbudget
      exact (up i hi.le z hz).trans
        (ih _ ⟨le_rfl, hs.monotone (Nat.le_succ _)⟩ hf)
    · refine Nat.le_induction (P := fun i _ => Good i) mid ?_ j hj
      intro i hi ih z hz hf
      exact (down (i+1) (Nat.succ_le_succ hi) z hz hf).trans
        (ih _ ⟨hs.monotone (Nat.le_succ _), le_rfl⟩ (hz.1.trans hf))
  obtain ⟨j, hj⟩ := cover h hy
  exact all j y ⟨hj.1, hj.2.le⟩ hyf

/-- The endpoint bound propagates through each cell by the geometric
majorant for all feasible consumption streams. -/
private lemma bounded (hm : 0 < m) (h : P.Steps m r x)
    (hr : ∀ n, 0 < r n) (v : Matches P r x V) (n : ℕ)
    {k : ℝ} (hk : k ∈ Ico (r n) (r (n+1))) :
    0 ≤ V k ∧ V k ≤ P.ceiling*k^P.d := by
  have hk0 := (hr n).le.trans hk.1
  have hf := (affordable hm h hr n).le.trans (mul_le_mul_of_nonneg_left hk.1 P.return_pos.le)
  have hb := sub_nonneg.mpr hf
  have hpos := Real.rpow_nonneg (hr (n+1)).le P.d
  rw [v n k hk]
  unfold branch anchor
  refine ⟨add_nonneg (Real.rpow_nonneg hb _)
    (mul_nonneg P.delta_pos.le (mul_nonneg hpos (h.cap (n+1)).1)), ?_⟩
  have hs : 0 < 1-P.δ*P.R^P.d := sub_pos.mpr P.finite
  have he : P.ceiling*(1-P.δ*P.R^P.d) = P.R^P.d := by
    unfold ceiling
    rw [mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
  calc
    _ ≤ (P.R*k)^P.d + P.δ*((P.R*k)^P.d*P.ceiling) := by
      apply add_le_add
      · exact Real.rpow_le_rpow hb (sub_le_self _ (hr (n+1)).le) P.d_pos.le
      · apply mul_le_mul_of_nonneg_left _ P.delta_pos.le
        exact mul_le_mul (Real.rpow_le_rpow (hr (n+1)).le hf P.d_pos.le)
          (h.cap (n+1)).2 (h.cap (n+1)).1 (Real.rpow_nonneg (mul_nonneg P.return_pos.le hk0) _)
    _ = _ := by
      rw [Real.mul_rpow P.return_pos.le hk0]
      linarith only [congrArg (fun t => t*k^P.d) he]

/-- The branch starting at a jump specifies its right limit. -/
private lemma from_right (v : Matches P r x V) (n : ℕ)
    {k : ℝ} (hk : k ∈ Ico (r n) (r (n+1))) : Tendsto V (𝓝[>] k) (𝓝 (V k)) := by
  have hc : Continuous (branch P r x n) :=
    ((Real.continuous_rpow_const P.d_pos.le).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
  have hnear : V =ᶠ[𝓝[>] k] branch P r x n := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hk.2)] with y hky hy
    exact v n y ⟨hk.1.trans (show k < y from hky).le, hy⟩
  change ContinuousWithinAt V (Ioi k) k
  exact hc.continuousWithinAt.congr_of_eventuallyEq hnear (v n k hk)

end VariableStair

open VariableStair in
/-- Starting at one, the variable staircase supports strict saving at
every balance. All choices, including those at jumps, are optimal against
every affordable alternative in the domain of the tail. -/
theorem variable_stair {P : Market} {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hp : m^P.γ=P.η*P.R) {r x : ℕ → ℝ} (h : P.Steps m r x) :
    ∃ g V : ℝ → ℝ, P.TailLaw (Set.Ici 1) g V := by
  have hr (n : ℕ) : 0 < r n := by
    induction n with
    | zero => rw [h.base]; exact one_pos
    | succ n ih =>
      rw [h.next n]
      exact mul_pos ih (hm.trans (hm1.trans (h.gt n)))
  have hs : StrictMono r := strictMono_nat_of_lt_succ (fun n => by
    rw [h.next n]
    exact lt_mul_of_one_lt_right (hr n) (h.gt n))
  let i (k : ℝ) := Nat.find (h.reaches k)
  let g (k : ℝ) := r (i k)
  let V (k : ℝ) := (P.R*k-g k)^P.d + P.δ*anchor P r x (i k)
  have hi (n : ℕ) (k : ℝ) (hk : k ∈ Ico (r n) (r (n+1))) : i k = n+1 := by
    apply (Nat.find_eq_iff _).mpr
    exact ⟨hk.2, fun j hj => not_lt.mpr ((hs.monotone (Nat.le_of_lt_succ hj)).trans hk.1)⟩
  have hg (n : ℕ) (k : ℝ) (hk : k ∈ Ico (r n) (r (n+1))) : g k = r (n+1) :=
    congrArg r (hi n k hk)
  have hv : Matches P r x V := by
    intro n k hk
    unfold V branch
    rw [hg n k hk, hi n k hk]
  refine ⟨g, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, hn⟩ := cover h hk
    rw [hg n k hn]
    exact hn.2
  · intro k hk
    obtain ⟨n, hn⟩ := cover h hk
    rw [hg n k hn]
    exact (affordable hm h hr n).le.trans (mul_le_mul_of_nonneg_left hn.1 P.return_pos.le)
  · intro k hk
    obtain ⟨n, hn⟩ := cover h hk
    rw [hv n k hn, hg n k hn, start hm h hr hs hv (n+1)]
    rfl
  · intro k hk y hy hf
    obtain ⟨n, hn⟩ := cover h hk
    rw [hg n k hn]
    exact optimal hm hp h hr hs hv n hn hy hf
  · intro k hk
    obtain ⟨n, hn⟩ := cover h hk
    exact bounded hm h hr hv n hn
  · intro k hk
    obtain ⟨n, hn⟩ := cover h hk
    exact from_right hv n hn

#print axioms variable_stair

end GlobalStrictSaving.Market

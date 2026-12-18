import BoundaryTail
import BoundaryStep
import BoundaryFall
import ReturnTest

/-!
A second proof of no dissaving exactly at the benchmark. A strict drop
puts the normalized current payoff below a level s. A pair of deviations
then bounds the entire upper tail by s. The limiting price comparison
rules this out, without requiring a limit for the saving ratio.
-/

noncomputable section
open Set Filter Topology
namespace GlobalStrictSaving.Market
namespace AtBenchmark
variable {P : Market} {s k p : ℝ} {g : ℝ → ℝ}

def level (P : Market) (t : ℝ) : ℝ :=
  (P.B^P.d - (P.δ-P.η)*(P.B*t)^P.d)/(1-P.δ)

lemma level_one (P : Market) : level P 1 = P.B^P.d + P.η*(P.B^P.d/(1-P.δ)) := by
  unfold level
  rw [mul_one]
  have h := P.gap
  field_simp
  ring

/-- Strict margin on the interior follows by concavity between one and R.
At R the margin is positive by the planner restriction. -/
lemma level_margin (eq : P.η*P.B = 1-P.δ) {t : ℝ}
    (ht : 1 < t) (htR : t < P.R) : P.R < level P t*(P.B*t)^P.γ := by
  have hR := P.return_pos
  have hB := P.B_pos
  have ht0 := zero_lt_one.trans ht
  have hbt := mul_pos hB ht0
  have hp : P.δ*P.R < P.R^P.γ := by
    have h := mul_lt_mul_of_pos_right (show P.δ*P.R^P.d < 1 from P.finite) (Real.rpow_pos_of_pos hR P.γ)
    rw [mul_assoc,mul_comm (P.R^P.d),Turning.power_product P hR,one_mul] at h
    exact h
  let u := (P.R-t)/P.B
  let v := (t-1)/P.B
  have hu : 0 < u := div_pos (sub_pos.mpr htR) hB
  have hv : 0 < v := div_pos (sub_pos.mpr ht) hB
  have sum : u+v=1 := by
    rw [show u+v = (P.R-t+t-1)/P.B by unfold u v;ring,sub_add_cancel]
    exact div_self hB.ne'
  have mix : u*1+v*P.R=t := by
    unfold u v
    rw [mul_one,div_mul_eq_mul_div,← add_div,div_eq_iff hB.ne']
    unfold B; ring
  have hj := (Real.concaveOn_rpow P.gamma_pos.le P.gamma_lt.le).2
    (show (1:ℝ) ∈ Ici (0:ℝ) from (zero_le_one : (0:ℝ) ≤ 1)) (show P.R ∈ Ici (0:ℝ) from hR.le) hu.le hv.le sum
  change u*(1:ℝ)^P.γ+v*P.R^P.γ ≤ (u*1+v*P.R)^P.γ at hj
  rw [mix,Real.one_rpow] at hj
  have he1 : P.η*P.R+(P.δ-P.η) = 1 := by unfold B at eq;linarith only [eq]
  have hd : P.η*P.R+(P.δ-P.η)*t < t^P.γ := by
    calc
      _ = (u+v)*(P.η*P.R)+(P.δ-P.η)*(u*1+v*P.R) := by rw [mix,sum,one_mul]
      _ = u*1+v*(P.δ*P.R) := by linarith only [congrArg (fun z => u*z) he1]
      _ < _ := (add_lt_add_right (mul_lt_mul_of_pos_left hp hv) (u*1)).trans_le hj
  have ident : (P.B^P.d - (P.δ-P.η)*(P.B*t)^P.d)*(P.B*t)^P.γ =
      P.B*t^P.γ - (P.δ-P.η)*(P.B*t) := by
    rw [sub_mul,mul_assoc (P.δ-P.η),mul_comm ((P.B*t)^P.d),Turning.power_product P hbt,
      Real.mul_rpow hB.le ht0.le,← mul_assoc,mul_comm (P.B^P.d),Turning.power_product P hB]
  rw [level,div_mul_eq_mul_div,lt_div_iff₀ P.gap,ident]
  linarith only [mul_lt_mul_of_pos_left hd hB,congrArg (fun z => P.R*z) eq]

lemma choose_level (eq : P.η*P.B = 1-P.δ)
    (lo : P.w g k < P.B^P.d + P.η*(P.B^P.d/(1-P.δ))) :
    ∃ s p : ℝ, P.w g k ≤ s ∧ s < P.B^P.d + P.η*(P.B^P.d/(1-P.δ)) ∧ 0 < s ∧
    0 < p ∧ P.R < s*p^P.γ ∧ (P.δ-P.η)*p^P.d < P.δ*s+P.B^P.d-s := by
  have cont : Continuous (level P) := (continuous_const.sub (continuous_const.mul
    ((Real.continuous_rpow_const P.d_pos.le).comp (continuous_const.mul continuous_id)))).div_const _
  rw [← level_one] at lo
  have near : ∀ᶠ t in 𝓝[>] (1:ℝ), P.w g k < level P t :=
    eventually_nhdsWithin_of_eventually_nhds (continuousAt_const.eventually_lt cont.continuousAt lo)
  have htR : ∀ᶠ t in 𝓝[>] (1:ℝ), t < P.R :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds P.return_gt)
  obtain ⟨t,⟨hwt,hr⟩,ht⟩ := ((near.and htR).and
    (show ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin)).exists
  have hbt := mul_pos P.B_pos (zero_lt_one.trans ht)
  have hpow := Real.rpow_pos_of_pos hbt P.γ
  have hp := level_margin eq ht hr
  obtain ⟨s,hlo,hhi⟩ := exists_between (max_lt hwt ((div_lt_iff₀ hpow).mpr hp))
  obtain ⟨hws,hps⟩ := max_lt_iff.mp hlo
  have ho : level P t ≤ level P 1 := by
    refine div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by rw [mul_one];exact P.B_pos.le)
        ?_ P.d_pos.le) (sub_nonneg.mpr P.η_lt.le)) _) P.gap.le
    exact mul_le_mul_of_nonneg_left ht.le P.B_pos.le
  rw [level_one] at ho
  refine ⟨s,P.B*t,hws.le,hhi.trans_le ho,(div_pos P.return_pos hpow).trans hps,
    hbt,(div_lt_iff₀ hpow).mp hps,?_⟩
  linarith only [(lt_div_iff₀ P.gap).mp hhi]


lemma propagate (e : P.Equilibrium g) (hk : P.a ≤ k) (hk0 : 0 < k)
    (lo : P.w g k ≤ s) (hs : 0 < s) (hp : 0 < p)
    (price : P.R < s*p^P.γ) (cost : (P.δ-P.η)*p^P.d < P.δ*s+P.B^P.d-s) :
    ∀ᶠ u in atTop, P.w g u ≤ s := by
  have hpow := Real.continuous_rpow_const P.d_pos.le
  have h1 : Continuous (fun t : ℝ => (P.δ-P.η)*(P.R*(t-1)+t*p)^P.d) :=
    continuous_const.mul (hpow.comp ((continuous_const.mul (continuous_id.sub continuous_const)).add
      (continuous_id.mul continuous_const)))
  have h2 : Continuous (fun t : ℝ => P.δ*s*t^P.d+(P.R-t)^P.d-s) :=
    ((continuous_const.mul hpow).add (hpow.comp (continuous_const.sub continuous_id))).sub
      continuous_const
  have hnear : ∀ᶠ t in 𝓝[>] (1:ℝ), t < P.R ∧
      (P.δ-P.η)*(P.R*(t-1)+t*p)^P.d < P.δ*s*t^P.d+(P.R-t)^P.d-s := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply (eventually_lt_nhds P.return_gt).and
    refine h1.continuousAt.eventually_lt h2.continuousAt ?_
    simpa only [B,sub_self,mul_zero,one_mul,zero_add,Real.one_rpow,mul_one] using cost
  obtain ⟨a,ha,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  have ha1 : 1 < a := ha
  have ha0 := zero_lt_one.trans ha1
  have step (u : ℝ) (hu : P.a ≤ u) (hu0 : 0 < u) (hwu : P.w g u ≤ s)
      (t : ℝ) (htt : t ∈ Icc 1 a) : P.w g (t*u) ≤ s := by
    rcases htt.1.eq_or_lt with h|h
    · rw [← h,one_mul];exact hwu
    have v := ht (show t ∈ Ioc 1 a from ⟨h,htt.2⟩)
    exact level_step e hu hu0 hs hp price h v.1 v.2 hwu
  have lower (n : ℕ) := hk.trans (le_mul_of_one_le_left hk0.le (one_le_pow₀ ha1.le (n:=n)))
  have iter (n : ℕ) : P.w g (a^n*k) ≤ s := by
    induction n with
    | zero => simpa using lo
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact step _ (lower n) (mul_pos (pow_pos ha0 n) hk0) ih a ⟨ha1.le,le_rfl⟩
  filter_upwards [eventually_ge_atTop k] with u hu
  obtain ⟨n,hn,hnu⟩ := exists_nat_pow_near ((one_le_div hk0).mpr hu) ha1
  have hnk := mul_pos (pow_pos ha0 n) hk0
  have hreach : u/(a^n*k) ∈ Icc 1 a := by
    refine ⟨(one_le_div hnk).mpr ((le_div_iff₀ hk0).mp hn),(div_le_iff₀ hnk).mpr ?_⟩
    rw [pow_succ'] at hnu
    rw [← mul_assoc]
    exact ((div_lt_iff₀ hk0).mp hnu).le
  simpa only [div_mul_cancel₀ _ hnk.ne'] using step _ (lower n) hnk (iter n) _ hreach

end AtBenchmark

/-- No fall at equality. All conditions on the objective and deviations
come from the same stationary game as in the strict comparison. -/
theorem no_drop_at_benchmark {P : Market} {g : ℝ → ℝ} (e : P.Equilibrium g)
    (h : P.R = 1 + (1-P.δ)/(P.β*P.δ)) {k : ℝ} (hk : P.a ≤ k) (hp : 0 < k) :
    k ≤ g k := by
  have eq : P.η*P.B = 1-P.δ := by
    rw [B,h,add_sub_cancel_left]
    exact mul_div_cancel₀ _ P.η_pos.ne'
  by_contra! hd
  obtain ⟨s,p,hlo,hhi,hs,hp',hprice,hcost⟩ :=
    AtBenchmark.choose_level eq (strict_drop e eq hk hp hd)
  exact no_low_tail e eq hhi (AtBenchmark.propagate e hk hp hlo hs hp' hprice hcost)

#print axioms no_drop_at_benchmark
end GlobalStrictSaving.Market

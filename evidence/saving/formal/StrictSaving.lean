import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
A formal proof that a tail of weak dissaving cannot satisfy the normalized
accounting and incentive conditions of a stationary Markov equilibrium for
CRRA utility, 0 < γ < 1, R > 1 + (1-δ)/(βδ).

The assumptions of the main theorem use d = 1 - γ,
v(k) = d V(k)/k^d, w(k) = d W(k)/k^d, and p(k) = g(k)/k.
The value at zero of the normalized function v is immaterial when p = 0.
-/

open Set Filter
namespace StrictSaving

private lemma powers {x d γ : ℝ} (hx : 0 < x) (hdγ : d + γ = 1) :
    x ^ d * x ^ γ = x := by rw [← Real.rpow_add hx, hdγ, Real.rpow_one]

private lemma small_ratio {R η lmb δ γ d p : ℝ}
    (hR : 1 < R) (hγ : 0 < γ) (hγ1 : γ < 1) (hdγ : d + γ = 1)
    (hl : η + lmb = δ) (hδR : δ * R ^ d < 1) (hhigh : 1 < η * R + lmb)
    (hp : p ∈ Icc 0 1) :
    p ^ γ < η * R + lmb * p := by
  have hR0 : 0 < R := by linarith
  have h1 : 0 ≤ p := hp.1
  have h2 : p ≤ 1 := hp.2
  have hd : 0 < R - p := by linarith
  have hc : δ * R < R ^ γ := by
    have hm := mul_lt_mul_of_pos_right hδR (Real.rpow_pos_of_pos hR0 γ)
    rw [mul_assoc, powers hR0 hdγ, one_mul] at hm
    exact hm
  let a := (R - 1) / (R - p)
  let b := (1 - p) / (R - p)
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hcent : a * p + b * R = 1 := by unfold a b; field_simp; ring
  have hj := (Real.concaveOn_rpow hγ.le hγ1.le).2
    (show p ∈ Ici (0 : ℝ) from h1) (show R ∈ Ici (0 : ℝ) from hR0.le) ha hb hab
  simp only [smul_eq_mul, hcent, Real.one_rpow] at hj
  by_contra! he
  have hRge : η * R + lmb * R ≤ R ^ γ := by rw [← add_mul, hl]; exact hc.le
  have hp1 := mul_le_mul_of_nonneg_left he ha
  have hR1 := mul_le_mul_of_nonneg_left hRge hb
  have hmix : a * (η * R + lmb * p) + b * (η * R + lmb * R) = η * R + lmb := by
    calc
      _ = (a + b) * (η * R) + lmb * (a * p + b * R) := by ring
      _ = _ := by rw [hab, hcent]; ring
  linarith

private lemma price_exists {R η N γ : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hN : 0 < N) (hγ : 0 < γ) :
    ∃ P, 0 < P ∧ P < R ∧ P ^ γ = η * N * (R-P) ^ γ := by
  let f := fun P : ℝ => P ^ γ - η * N * (R-P) ^ γ
  have hc : Continuous f :=
    (Real.continuous_rpow_const hγ.le).sub
      (continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp
        (continuous_const.sub continuous_id)))
  have h0 : f 0 < 0 := by
    simp only [f, Real.zero_rpow hγ.ne', sub_zero]
    exact sub_neg.mpr (by positivity)
  have ht : 0 < f R := by
    simp only [f, sub_self, Real.zero_rpow hγ.ne', mul_zero, sub_zero]
    positivity
  obtain ⟨P, hP, hPe⟩ := intermediate_value_Icc hR.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f R) from ⟨h0.le, ht.le⟩)
  have hp : 0 < P := lt_of_le_of_ne hP.1 (by rintro rfl; exact h0.ne hPe)
  have hpr : P < R := lt_of_le_of_ne hP.2 (by rintro rfl; exact ht.ne' hPe)
  exact ⟨P, hp, hpr, sub_eq_zero.mp hPe⟩

private lemma strict_objective {R η N γ d P p : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hdγ : d + γ = 1)
    (hP : 0 < P) (hPR : P < R) (hPe : P ^ γ = η * N * (R-P) ^ γ)
    (hp : 0 ≤ p) (hpR : p < R) (hne : p ≠ P) :
    (R-p)^d + η * N * p^d < (R-P)^d + η * N * P^d := by
  have hR : 0 < R := by linarith
  have hc : 0 < R-P := by linarith
  have hcp : 0 < R-p := by linarith
  let a := (R-P)/R
  let b := P/R
  let x := (R-p)/(R-P)
  let y := p/P
  have ha : 0 < a := div_pos hc hR
  have hb : 0 < b := div_pos hP hR
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have hx : 0 ≤ x := (div_pos hcp hc).le
  have hy : 0 ≤ y := div_nonneg hp hP.le
  have hxy : x ≠ y := by
    intro he
    have hh := (div_eq_div_iff hc.ne' hP.ne').mp he
    exact hne (mul_left_cancel₀ hR.ne' (show R*p=R*P by linarith))
  have hcent : a*x+b*y=1 := by unfold a x b y; field_simp; ring
  have hj := (Real.strictConcaveOn_rpow hd hd1).2
    (show x ∈ Ici (0 : ℝ) from hx) (show y ∈ Ici (0 : ℝ) from hy) hxy ha hb hab
  simp only [smul_eq_mul, hcent, Real.one_rpow] at hj
  have hmul := mul_lt_mul_of_pos_left hj hR
  have hax : R * (a * x ^ d) = (R-p)^d * (R-P)^γ := by
    unfold a x
    rw [Real.div_rpow hcp.le hc.le]
    have hpd := powers hc hdγ
    have hpos := Real.rpow_pos_of_pos hc d
    field_simp
    nlinarith [congrArg (fun z => (R-p)^d*z) hpd]
  have hby : R * (b * y ^ d) = p^d * P^γ := by
    unfold b y
    rw [Real.div_rpow hp hP.le]
    have hpd := powers hP hdγ
    have hpos := Real.rpow_pos_of_pos hP d
    field_simp
    nlinarith [congrArg (fun z => p^d*z) hpd]
  rw [mul_add, hax, hby, mul_one] at hmul
  have heq : η * N * P^d * (R-P)^γ = P := by
    calc
      _ = P^d * (η*N*(R-P)^γ) := by ring
      _ = _ := by rw [← hPe, powers hP hdγ]
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hc.le γ)
  rw [add_mul, add_mul, heq, powers hc hdγ]
  rw [hPe] at hmul
  linarith

private lemma static_gap
    {R η lmb δ β d γ N : ℝ} (hR : 1 < R) (hβ : 0 < β)
    (hη : 0 < η) (hN : 0 < N)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hdγ : d + γ = 1)
    (he : η = β * δ) (hl : η + lmb = δ)
    (hδR : δ * R ^ d < 1) (hhigh : 1 < η * R + lmb) :
    ∃ P m : ℝ, 0 < P ∧ P < R ∧
      m < (R-P)^d + η * N * P^d ∧
      ∀ p ∈ Icc (0 : ℝ) 1, min ((R-p)^d + η * N * p^d)
        (β*N+(1-β)*(R-p)^d) ≤ m := by
  have hR0 : 0 < R := by linarith
  have hd : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  obtain ⟨P, hP, hPR, hPe⟩ := price_exists hR0 hη hN hγ
  let f := fun p : ℝ => min ((R-p)^d + η*N*p^d) (β*N+(1-β)*(R-p)^d)
  have hc : Continuous f := by
    have hw := Real.continuous_rpow_const hd.le
    have hu : Continuous (fun p : ℝ => (R-p)^d) :=
      hw.comp (continuous_const.sub continuous_id)
    exact (hu.add (continuous_const.mul hw)).min (continuous_const.add (continuous_const.mul hu))
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨P, f p, hP, hPR, ?_, fun t ht => hpm ht⟩
  by_cases hs : p=P
  · subst p
    apply lt_of_le_of_lt (min_le_right _ _)
    have h1 := small_ratio hR hγ hγ1 hdγ hl hδR hhigh hp
    have hC : 0 < R-P := by linarith
    have hM : N < (R-P)^d + δ*N*P^d := by
      apply lt_of_mul_lt_mul_right _ (mul_nonneg hη.le (Real.rpow_nonneg hC.le γ))
      have hx : P^d * (η*N*(R-P)^γ) = P := by rw [← hPe, powers hP hdγ]
      have hy := powers hC hdγ
      rw [hPe] at h1
      linear_combination h1 + P*hl - δ*hx - η*hy
    rw [he]
    linear_combination β*hM
  · exact lt_of_le_of_lt (min_le_left _ _)
      (strict_objective hd hd1 hdγ hP hPR hPe hp.1 (lt_of_le_of_lt hp.2 hR) hs)

private lemma uniform_upper
    {v : ℝ → ℝ} {C N d ε : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hd : 0 < d) (hε : 0 < ε)
    (hglobal : ∀ x, 0 ≤ x → v x ≤ C)
    (htail : ∀ᶠ x in atTop, v x < N + ε) :
    ∀ᶠ x in atTop, ∀ p ∈ Icc (0 : ℝ) 1,
        v (p*x)*p^d ≤ N*p^d + ε := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp htail
  let t := (ε/C)^(d⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hε hC) _
  have he : C*t^d = ε := by
    unfold t
    rw [Real.rpow_inv_rpow (div_pos hε hC).le hd.ne']
    field_simp
  filter_upwards [eventually_ge_atTop (X/t), eventually_ge_atTop (0 : ℝ)] with x hx hx0
  intro p hp
  have h0 : 0 ≤ p := hp.1
  have hq := Real.rpow_nonneg h0 d
  by_cases hp' : p ≤ t
  · have hv := mul_le_mul_of_nonneg_right (hglobal (p*x) (mul_nonneg h0 hx0)) hq
    have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hp' hd.le) hC.le
    linarith [mul_nonneg hN.le hq]
  · have hpx : X ≤ p*x := by
      have ht' := (div_le_iff₀ ht).mp hx
      exact ht'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hp') hx0)
    have hv := mul_le_mul_of_nonneg_right (hX _ hpx).le hq
    have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_one h0 hp.2 hd.le) hε.le
    linarith

/-- The high-return contradiction, without regularity assumptions on p, v or w.
The bounds below come from consuming down to the floor and from the feasibility
bound on the consumption stream. Only eventual comparisons against each fixed
saving ratio are used. -/
theorem no_dissaving_tail
    (R β δ γ : ℝ) (v w p : ℝ → ℝ)
    (hR : 1 < R) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (hδR : δ * R ^ (1-γ) < 1)
    (hhigh : 1-δ < β * δ * (R-1))
    (hupper : ∃ C > 0, ∀ x, 0 ≤ x → v x ≤ C)
    (hlower : ∃ c > 0, ∀ᶠ x in atTop, c ≤ v x)
    (hpayoff : ∀ᶠ x in atTop,
        w x = (R-p x)^(1-γ) + β*δ*v (p x*x)*(p x)^(1-γ) ∧
        w x = β*v x + (1-β)*(R-p x)^(1-γ))
    (hdev : ∀ t, 0 < t → t < R → ∀ᶠ x in atTop,
        (R-t)^(1-γ) + β*δ*v (t*x)*t^(1-γ) ≤ w x) :
    ¬ (∀ᶠ x in atTop, p x ∈ Icc (0 : ℝ) 1) := by
  intro hfall
  obtain ⟨C, hC, hc⟩ := hupper
  obtain ⟨c, hc', hc''⟩ := hlower
  let N := limsup v atTop
  let η := β*δ
  let d := 1-γ
  have hd : 0 < d := by unfold d; linarith
  have hη : 0 < η := mul_pos hβ hδ
  have hη1 : η < 1 := by unfold η; nlinarith
  have hbu : IsBoundedUnder (· ≤ ·) atTop v := by
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using hc x hx
  have hco : IsCoboundedUnder (· ≤ ·) atTop v :=
    isCoboundedUnder_le_of_eventually_le atTop hc''
  have hN : 0 < N := lt_of_lt_of_le hc' (le_limsup_of_frequently_le hc''.frequently hbu)
  obtain ⟨P, m, hP, hPR, hgap, hcap⟩ := static_gap
    (lmb := δ-η) (d := d) hR hβ hη hN hγ hγ1 (by unfold d; ring)
    rfl (by ring) hδR (by unfold η; linarith)
  let ε := ((R-P)^d + η*N*P^d - m) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  have htail : ∀ᶠ x in atTop, v x < N + ε :=
    eventually_lt_of_limsup_lt (show N < N+ε by linarith) hbu
  have hu := uniform_upper hC hN hd hε hc htail
  have hlow : ∀ᶠ x in atTop, w x ≤ m + ε := by
    filter_upwards [hfall, hpayoff, htail, hu] with x hp hw hvt hv
    have h1 := hv _ hp
    have h2 := hcap _ hp
    have hx : w x = (R-p x)^d + η*v (p x*x)*(p x)^d := hw.1
    have hy : w x = β*v x + (1-β)*(R-p x)^d := hw.2
    rcases min_le_iff.mp h2 with hm|hm
    · linarith [mul_le_mul_of_nonneg_left h1 hη.le, mul_le_mul_of_nonneg_right hη1.le hε.le]
    · linarith [mul_le_mul_of_nonneg_left hvt.le hβ.le, mul_le_mul_of_nonneg_right hβ1.le hε.le]
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlow.and (hdev P hP hPR))
  have hpw := Real.rpow_pos_of_pos hP d
  have hf : ∃ᶠ y in atTop, N - ε/(η*P^d) < v y :=
    frequently_lt_of_lt_limsup hco (show N - ε/(η*P^d) < N from
      sub_lt_self _ (div_pos hε (mul_pos hη hpw)))
  obtain ⟨y, hy, hny⟩ := frequently_atTop.mp hf (X * P)
  obtain ⟨hup, hdown⟩ := hX (y/P) ((le_div_iff₀ hP).mpr hy)
  rw [mul_div_cancel₀ _ hP.ne'] at hdown
  change (R-P)^d + η * v y * P^d ≤ w (y/P) at hdown
  have hiy : (N-v y)*(η*P^d) < ε := (lt_div_iff₀ (mul_pos hη hpw)).mp (by linarith)
  unfold ε at hup hiy
  linarith

#print axioms no_dissaving_tail
end StrictSaving

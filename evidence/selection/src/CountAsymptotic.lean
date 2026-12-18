import CountMonotone

/-!
# Limiting value of the normalized explicit bound

The capacity fraction need only converge to an interior point. This
proof concerns the closed bound, not the actual worst-case ratio.
-/
open Real Filter Topology
noncomputable section
namespace SelectionCounts

private theorem exponent_small {k : ℕ} (hk : 0 < k) :
    -(1/(k:ℝ)) ≤ exponent k ∧ exponent k ≤ 0 := by
  have hp : 0 < 2/(3*(k:ℝ)) := by positivity
  have ha := log_plus hp.le
  have hb : 0 ≤ 4*(2/(3*(k:ℝ)))^3/(3*(4+3*(2/(3*(k:ℝ))))) := by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (show 2/(3*(k:ℝ))-(2/(3*(k:ℝ)))^2/2 ≤ log (1+2/(3*(k:ℝ))) by
      linarith only [ha,hb]) (Nat.cast_nonneg (α := ℝ) k)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < 1+2/(3*(k:ℝ)) by positivity)) (Nat.cast_nonneg (α := ℝ) k)
  unfold exponent
  constructor
  · refine le_trans ?_ (sub_le_sub (sub_le_sub h1 le_rfl) le_rfl)
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · refine le_trans (sub_le_sub (sub_le_sub h2 le_rfl) le_rfl) ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem cost_small {k n : ℕ} (h : k < n) :
    cost n k ≤ 1/(↑(n-k):ℝ) := by
  have hn : 0 < n := by omega
  have hr : 0 < n-k := by omega
  have hr' : (1:ℝ) ≤ (↑(n-k):ℝ) := by exact_mod_cast hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast h
  have h1 : (k:ℝ)/(12*(↑(n-k):ℝ)*n) ≤ 1/(12*(↑(n-k):ℝ)) := by
    field_simp
    linarith only [hk']
  have h2 : (1:ℝ)/(144*n^2) ≤ 1/(144*(↑(n-k):ℝ)) := by
    field_simp
    have hb : (↑(n-k):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n k
    nlinarith only [hn',hb]
  have h3 : cost1 n k ≤ 2/(9*(↑(n-k):ℝ)) := by
    have hden : 9*(↑(n-k):ℝ)*n ≤
        9*(2*(↑(n-k):ℝ)-2/3)*(2*(n:ℝ)+2/3) := by
      exact mul_le_mul (by linarith only [hr']) (by linarith only [hn'])
        (by positivity) (by linarith only [hr'])
    refine le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*((k:ℝ)+4/9))
      (by positivity) hden) ?_
    field_simp
    linarith only [hk']
  calc
    cost n k ≤ 1/(12*(↑(n-k):ℝ))+1/(144*(↑(n-k):ℝ))+2/(9*(↑(n-k):ℝ)) :=
      add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by field_simp; norm_num

private theorem limit_form {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (1-√(1-(x/(2-x))^2))/(x/(2-x)*√(2*π)) =
      (1-√(1-x))/(√(2*π)*(1+√(1-x))) := by
  have hp : 0 < 2-x := by linarith
  have hn := sub_pos.mpr hx'
  have hh : (x/(2-x)) < 1 := (div_lt_one hp).mpr (by linarith)
  have hl : 0 < x/(2-x) := by positivity
  have hs := Real.sq_sqrt hn.le
  have he : √(1-(x/(2-x))^2) = 2*√(1-x)/(2-x) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by nlinarith only [hl,hh]),div_pow,div_pow,mul_pow,hs]
    field_simp
    ring
  rw [he]
  field_simp
  linarith only [hs]

theorem sharp_limit {n k : ℕ → ℕ}
    (hk : ∀ j, 0 < k j) (hn : ∀ j, k j < n j)
    (hbig : Tendsto k atTop atTop) {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hratio : Tendsto (fun j => (k j:ℝ)/n j) atTop (𝓝 x)) :
    Tendsto (fun j => sharp (n j) (k j)/(frac (n j) (k j)/√(k j)))
      atTop (𝓝 ((1-√(1-x))/(√(2*π)*(1+√(1-x))))) := by
  have hkbig : Tendsto (fun j => (k j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hbig
  have hnbig : Tendsto (fun j => (n j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.cast_le.mpr (hn j).le)) hkbig
  have hr : Tendsto (fun j => (↑(n j-k j):ℝ)) atTop atTop := by
    have he := Tendsto.pos_mul_atTop (sub_pos.mpr hx') (hratio.const_sub 1) hnbig
    refine he.congr' (Eventually.of_forall fun j => ?_)
    have hn0 : 0 < n j := lt_trans (hk j) (hn j)
    dsimp only
    rw [Nat.cast_sub (hn j).le]
    field_simp
  have he : Tendsto (fun j => exponent (k j)) atTop (𝓝 0) := by
    have hu : Tendsto (fun j => 1/(k j:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hkbig
    have hl := hu.neg
    rw [neg_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => (exponent_small (hk j)).1) (fun j => (exponent_small (hk j)).2)
  have hc : Tendsto (fun j => cost (n j) (k j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hr) (fun j => (cost_pos (hk j) (hn j)).le)
      (fun j => cost_small (hn j))
  have ht : 0 < 2-x := by linarith
  have hf : Tendsto (fun j => frac (n j) (k j)) atTop (𝓝 (x/(2-x))) := by
    refine (hratio.div (hratio.const_sub 2) ht.ne').congr' (Eventually.of_forall fun j => ?_)
    have hn0 : 0 < n j := lt_trans (hk j) (hn j)
    have hw := width_pos (hn j)
    have hp : 0 < 2 - (k j:ℝ)/n j := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      unfold width at hw
      linarith
    simp only [Pi.div_apply,frac]
    rw [div_eq_div_iff hp.ne' hw.ne']
    field_simp
    unfold width
    ring
  have hs := ((hf.pow 2).const_sub 1).sqrt
  have hE := (Real.continuous_exp.tendsto _).comp he
  have hC := (Real.continuous_exp.tendsto _).comp hc.neg
  have hm := (hE.mul ((hs.mul hC).const_sub 1)).div (hf.mul_const (√(2*π))) (by positivity)
  simp only [neg_zero, Real.exp_zero, one_mul, mul_one] at hm
  rw [← limit_form hx hx']
  refine hm.congr' (Eventually.of_forall fun j => ?_)
  have ha := frac_pos (hk j) (hn j)
  have hk0 := hk j
  simp only [Pi.div_apply,Function.comp_apply,sharp,spread,Real.sqrt_mul (show 0 ≤ 2*π by positivity)]
  field_simp

end SelectionCounts

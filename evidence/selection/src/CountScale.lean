import CountSharp

/-!
# Factoring out a/√k for the capacity comparison
-/
open Real Set
noncomputable section
namespace SelectionCounts

def mesh (k : ℕ) : ℝ := 1/√k
def gain (k : ℕ) : ℝ := 2*k/(9*(k:ℝ)+6)+k/(12*(k:ℝ)+1)
def coeff (n k : ℕ) := frac n k/((1+spread n k)*√(2*π))
def inset (k r : ℝ) := 1/3+1/(36*k) + 2*(1+4/(9*k))/(9*(1-1/(3*r)))
def extra (n k : ℕ) := (1+spread n k)/spread n k * inset k (↑(n-k):ℝ)
def low (n k : ℕ) := coeff n k * (1+extra n k*mesh k^2)/(1+gain k*mesh k^2)

theorem mesh_pos {k : ℕ} (hk : 0 < k) : 0 < mesh k := by unfold mesh; positivity
theorem mesh_sq (k : ℕ) : mesh k ^ 2 = 1/(k:ℝ) := by
  rw [mesh,div_pow,Real.sq_sqrt (by positivity),one_pow]
theorem gain_pos {k : ℕ} (hk : 0 < k) : 0 < gain k := by unfold gain; positivity

private theorem log_aux {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => t-t^2/(2*(1+t))-log (1+t))
      (x^2/(2*(1+x)^2)) x := by
  have d := hasDerivAt_id' x
  have d1 := d.const_add 1
  have h2 := (d.fun_pow 2).div (d1.const_mul 2) (by dsimp; positivity)
  convert (d.fun_sub h2).fun_sub (d1.log (by dsimp; positivity)) using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem log_upper {x : ℝ} (hx : 0 < x) : log (1+x) ≤ x-x^2/(2*(1+x)) := by
  obtain ⟨t,ht,he⟩ := mvt (f := fun t : ℝ => t-t^2/(2*(1+t))-log (1+t))
    (g := fun t => t^2/(2*(1+t)^2)) hx (fun _ ht => log_aux ht.1)
  norm_num at he
  have := ht.1
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem exponent_le {k : ℕ} (hk : 0 < k) :
    exp (exponent k) ≤ 1/(1+gain k*mesh k^2) := by
  have hd : exponent k ≤ -(gain k*mesh k^2) := by
    have hg := log_upper (by positivity : 0 < 2/(3*(k:ℝ)))
    rw [exponent,mesh_sq,gain]
    refine le_trans (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (k:ℝ))) le_rfl) le_rfl) ?_
    field_simp
    ring_nf
    exact le_rfl
  have he := Real.add_one_le_exp (gain k * mesh k^2)
  have hp := gain_pos hk
  apply (Real.exp_le_exp.mpr hd).trans
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [he])

theorem inset_pos {k r : ℝ} (hk : 0 < k) (hr : 1 ≤ r) : 0 < inset k r := by
  have hp : 0 < r := by linarith
  have ht : 0 < 1-1/(3*r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  unfold inset
  positivity

theorem extra_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < extra n k := by
  have hs := spread_pos hk h
  exact mul_pos (by positivity) (inset_pos (by positivity)
    (show 1 ≤ (↑(n-k):ℝ) by exact_mod_cast (by omega : 1 ≤ n-k)))

theorem low_pos {n k : ℕ} (hk : 0 < k) (h : k < n) : 0 < low n k := by
  have ha := frac_pos hk h
  have hs := spread_pos hk h
  have he := extra_pos hk h
  have hd := gain_pos hk
  unfold low coeff
  positivity

end SelectionCounts

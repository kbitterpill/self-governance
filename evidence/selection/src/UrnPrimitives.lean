import UrnGrid

/-!
# The three functions controlling the averaged moments

Their integrals over [0,1] are 2 log 2 - 1, 3 - 4 log 2 and 1/4.
-/

open Set Real
noncomputable section
namespace SelectionUrn.Grid

def u (x : ℝ) : ℝ := x/(2-x)
def w (x : ℝ) : ℝ := x/(2-x)^3
def F (x : ℝ) : ℝ := -2 * log (2-x) - x
def G (x : ℝ) : ℝ := 4*(2-x)⁻¹ + 4 * log (2-x) + x
def H (x : ℝ) : ℝ := ((2-x)⁻¹)^2 - (2-x)⁻¹

private theorem gap {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < 2-x := by linarith [hx.2]

theorem tangent_u : LowerTangents F u where
  deriv z hz := by
    have hl := (((hasDerivAt_id' z).const_sub 2).log (gap hz).ne').const_mul (-2)
    convert hl.fun_sub (hasDerivAt_id' z) using 1 <;> try rfl
    have := gap hz
    unfold u
    field_simp
    ring
  nonneg _ hx := div_nonneg hx.1 (gap hx).le
  zero := by simp [u]
  lower x hx := by
    have h := gap hx
    refine ⟨2/(2-x)^2, by positivity, ?_⟩
    intro z hz
    have h' := gap hz
    have hid : u z - (u x + 2/(2-x)^2*(z-x)) =
        2*(z-x)^2/((2-z)*(2-x)^2) := by
      unfold u
      field_simp
      ring
    exact sub_nonneg.mp (hid.symm ▸ (by positivity : 0 ≤ 2*(z-x)^2/((2-z)*(2-x)^2)))

theorem tangent_square : LowerTangents G (fun x => (u x)^2) where
  deriv z hz := by
    have hl := (hasDerivAt_id' z).const_sub 2
    have hi := (hl.fun_inv (gap hz).ne').const_mul 4
    have hg := (hl.log (gap hz).ne').const_mul 4
    convert (hi.fun_add hg).fun_add (hasDerivAt_id' z) using 1 <;> try rfl
    have := gap hz
    unfold u
    field_simp
    ring
  nonneg _ _ := sq_nonneg _
  zero := by simp [u]
  lower x hx := by
    have hx' := tangent_u.nonneg x hx
    obtain ⟨d,hd,ht⟩ := tangent_u.lower x hx
    refine ⟨2*u x*d, by positivity, ?_⟩
    intro z hz
    linarith only [mul_le_mul_of_nonneg_left (ht z hz) hx', sq_nonneg (u z-u x)]

private theorem w_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    w x = (u x + 2*(u x)^2 + (u x)^3)/4 := by
  have := gap hx
  unfold w u
  field_simp
  ring

theorem tangent_w : LowerTangents H w where
  deriv z hz := by
    have hi := ((hasDerivAt_id' z).const_sub 2).fun_inv (gap hz).ne'
    convert (hi.fun_pow 2).fun_sub hi using 1 <;> try rfl
    have := gap hz
    unfold w
    norm_num
    field_simp
    ring
  nonneg x hx := div_nonneg hx.1 (pow_nonneg (gap hx).le 3)
  zero := by simp [w]
  lower x hx := by
    have hx' := tangent_u.nonneg x hx
    obtain ⟨d,hd,ht⟩ := tangent_u.lower x hx
    let c := 1+4*u x+3*(u x)^2
    have hc : 0 ≤ c := by unfold c; positivity
    refine ⟨c*d/4, by positivity, ?_⟩
    intro z hz
    have hz' := tangent_u.nonneg z hz
    have hh := mul_le_mul_of_nonneg_left (ht z hz) hc
    have hp : 0 ≤ (u z-u x)^2 * (2+u z+2*u x) := by positivity
    unfold c at hh ⊢
    rw [w_eq hx, w_eq hz]
    linarith only [hh,hp]

theorem u_avg {n : ℕ} (hn : 0 < n) :
    (∑ s ∈ Finset.range n, u (node n s)) / n ≤ 2 * log 2 - 1 := by
  refine (tangent_u.average hn).trans ?_
  norm_num [F]

theorem square_avg {n : ℕ} (hn : 0 < n) :
    (∑ s ∈ Finset.range n, (u (node n s))^2) / n ≤ 3 - 4 * log 2 := by
  refine (tangent_square.average hn).trans ?_
  norm_num [G]

theorem w_avg {n : ℕ} (hn : 0 < n) :
    (∑ s ∈ Finset.range n, w (node n s)) / n ≤ 1/4 := by
  refine (tangent_w.average hn).trans ?_
  norm_num [H]

end SelectionUrn.Grid

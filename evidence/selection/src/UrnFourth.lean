import UrnMoments

/-!
# Fourth moment estimate without a polynomial root argument

Let a = K+s-2Ks/N and b = (K-sK/N)(s-sK/N), so b=(N-1)v
where v is the variance. The fourth-moment gap, multiplied by
(N-2)(N-3), equals 6v((a-1)(N-a-1)-(N-2)v). The assumptions below
are weaker than the high-capacity range in the paper.
-/

noncomputable section
namespace SelectionUrn

private theorem products (N K s : ℝ) (hN : 7 ≤ N) (hK : 2 ≤ K)
    (hR : K ≤ N-2) (hs : 1 ≤ s) (ht : s ≤ N-1) :
    let x := K*(N-K)
    let y := s*(N-s)
    x*y/N^2 ≤ ((K+s-2*(K*s/N))-1) * (N-(K+s-2*(K*s/N))-1) := by
  intro x y
  let b := x*y/N^2
  have hn : 0 < N := by linarith
  have hx : 2*(N-2) ≤ x := by
    dsimp only [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hR)]
  have hy : N-1 ≤ y := by
    dsimp only [y]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]
  have hux : 4*x ≤ N^2 := by dsimp only [x]; nlinarith [sq_nonneg (N-2*K)]
  have huy : 4*y ≤ N^2 := by dsimp only [y]; nlinarith [sq_nonneg (N-2*s)]
  have hbx : 4*b ≤ x := by
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left huy (by linarith : 0 ≤ x)]
  have hby : 4*b ≤ y := by
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hux (by linarith : 0 ≤ y)]
  have hid : ((K+s-2*(K*s/N))-1) * (N-(K+s-2*(K*s/N))-1) =
      x + y - 4*b - (N-1) := by
    dsimp only [b, x, y]
    field_simp
    ring
  rw [hid]
  change b ≤ _
  linarith only [hN, hx, hy, hbx, hby]

theorem variance_nonneg {N K s : ℕ} (hN : 1 < N) (hK : K ≤ N) (hs : s ≤ N) :
    0 ≤ variance N K s := by
  have hn : (0:ℝ) < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have hK' : (0:ℝ) ≤ (N:ℝ)-K := sub_nonneg.mpr (by exact_mod_cast hK)
  have hs' : (0:ℝ) ≤ (N:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hs)
  rw [variance, coeff_formula (by omega : 0 < N)]
  positivity

theorem fourth_gap {N K s : ℕ} (hN : 1 < N) (hK : K ≤ N) (hs : s ≤ N) :
    let a := linCoeff N K s
    let v := variance N K s
    ((N:ℝ)-2)*((N:ℝ)-3) * (3*v^2 + v - moment N K s 4) =
      6*v * ((a-1) * ((N:ℝ)-a-1) - ((N:ℝ)-2)*v) := by
  dsimp only
  linear_combination
    -((N:ℝ)-2) * moment_four hN hK hs +
    (3*linCoeff N K s-3) * moment_three hN hK hs +
    3*((N:ℝ)-2)*variance N K s * variance_id hN K s

/-- Uniform bound for sampling without replacement. The draw count can
be zero. At least two tickets of each kind suffice for this proof. -/
theorem fourth_bound {N K s : ℕ} (hN : 7 ≤ N) (hK : 2 ≤ K)
    (hR : K+2 ≤ N) (hs : s < N) :
    moment N K s 4 ≤ 3*(variance N K s)^2 + variance N K s := by
  have hnk : K ≤ N := by omega
  by_cases hz : s = 0
  · subst s
    simp [moment, avg_zero hnk, variance, constCoeff, center]
  have hn : (7:ℝ) ≤ N := by exact_mod_cast hN
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hr : (K:ℝ) ≤ (N:ℝ)-2 := le_sub_iff_add_le.mpr (by exact_mod_cast hR)
  have ht : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hu : (s:ℝ) ≤ (N:ℝ)-1 := le_sub_iff_add_le.mpr (by exact_mod_cast (show s+1 ≤ N by omega))
  have hb : constCoeff N K s ≤
      (linCoeff N K s-1)*((N:ℝ)-linCoeff N K s-1) := by
    rw [coeff_formula (by omega : 0 < N)]
    exact products N K s hn hk hr ht hu
  have hN' : 1 < N := by omega
  have hv := variance_nonneg hN' hnk hs.le
  have hc : ((N:ℝ)-2)*variance N K s ≤
      (linCoeff N K s-1)*((N:ℝ)-linCoeff N K s-1) := by
    linarith only [hv, hb, variance_id hN' K s]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (show (0:ℝ) < (N:ℝ)-2 by linarith)
    (show (0:ℝ) < (N:ℝ)-3 by linarith))
  rw [fourth_gap hN' hnk hs.le]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hc)

end SelectionUrn

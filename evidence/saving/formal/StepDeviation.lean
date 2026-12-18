import TwoDecisions

/-!
Indifference on the proposed downward step. The continuation values
at the two targets may be arbitrary. Utility is in positive power units.
-/

namespace GlobalStrictSaving.Market

/-- At a richer balance the larger of two previously tied targets
strictly dominates the smaller one. No regularity of the continuation. -/
theorem strict_switch (P : Market) (V : ℝ → ℝ)
    {K L H k : ℝ} (hlo : L < H) (hfeas : H ≤ P.R*K) (hk : K < k)
    (htie : (P.R*K-H)^P.d + P.η*V H = (P.R*K-L)^P.d + P.η*V L) :
    (P.R*k-L)^P.d + P.η*V L < (P.R*k-H)^P.d + P.η*V H := by
  let a := P.R*K-H
  let b := P.R*k-L
  let t := (H-L)/(b-a)
  have hab : a < b := by
    unfold a b
    linarith [mul_lt_mul_of_pos_left hk P.return_pos]
  have ht : 0 < t := div_pos (sub_pos.mpr hlo) (sub_pos.mpr hab)
  have ht' : t < 1 := by
    apply (div_lt_one (sub_pos.mpr hab)).mpr
    unfold a b
    linarith [mul_lt_mul_of_pos_left hk P.return_pos]
  have nt := sub_pos.mpr ht'
  have ha : a ∈ Set.Ici (0:ℝ) := sub_nonneg.mpr hfeas
  have hb : b ∈ Set.Ici (0:ℝ) := (show 0 ≤ a from ha).trans hab.le
  have hc := (Real.strictConcaveOn_rpow P.d_pos P.d_lt).2 ha hb hab.ne
  have h1 := hc ht nt (by ring)
  have h2 := hc nt ht (by ring)
  have hmul : t*(b-a) = H-L := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have e1 : t*a + (1-t)*b = P.R*k-H := by
    calc
      _ = b-t*(b-a) := by ring
      _ = _ := by rw [hmul];unfold b;ring
  have e2 : (1-t)*a+t*b = P.R*K-L := by
    calc
      _ = a+t*(b-a) := by ring
      _ = _ := by rw [hmul];unfold a;ring
  simp only [smul_eq_mul,e1,e2] at h1 h2
  change a^P.d + P.η*V H = _ at htie
  change b^P.d + P.η*V L < _
  linarith only [h1,h2,htie]

#print axioms strict_switch
end GlobalStrictSaving.Market

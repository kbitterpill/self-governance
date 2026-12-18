import StoppedCore

/-!
# A direct finite expression at small capacity

Factor out exp(-k) before evaluating the integral. Integration of a
single derivative gives the recurrence for the remaining quantity Q.
-/

open Real Finset intervalIntegral
noncomputable section
namespace SelectionStop

def term (K a : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  exp ((a-1)*(s-K)) * (s^j / j.factorial)

def Q (K a : ℝ) (j : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..K, term K a j s

def countPart (k : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range k, z^(j+1) * ((k:ℝ)^(k-(j+1))/(k-(j+1)).factorial)

theorem factored (k : ℕ) (a : ℝ) :
    M k a = exp (-(k:ℝ)) * (countPart k (exp (-a)) + Q k a (k-1)) := by
  rw [M,mul_add]
  congr 1
  · rw [missing,countPart,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [poisson,← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm (-a)]
    ring
  · rw [early,Q,← integral_const_mul]
    apply integral_congr
    intro s _
    dsimp only [arrival,term]
    have hi : exp (-a*((k:ℝ)-s))*exp (-s) = exp (-(k:ℝ))*exp ((a-1)*(s-k)) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [hi]
    ring

theorem countPart_mono (k : ℕ) {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) :
    countPart k z ≤ countPart k w := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hw _) (by positivity)

private theorem term_cont (K a : ℝ) (j : ℕ) : Continuous (term K a j) := by
  unfold term
  fun_prop

theorem Q_zero (K a : ℝ) :
    (a-1) * Q K a 0 = 1-exp (-(a-1)*K) := by
  let f := fun s => exp ((a-1)*(s-K))
  have hd (s : ℝ) : HasDerivAt f ((a-1)*term K a 0 s) s := by
    have h := (((hasDerivAt_id' s).sub_const K).const_mul (a-1)).exp
    convert h using 1
    try rfl
    simp [term,mul_comm]
  rw [Q, ← integral_const_mul, integral_eq_sub_of_hasDerivAt (f := f)
    (fun s _ => hd s) (((term_cont K a 0).intervalIntegrable _ _).const_mul _)]
  simp [f]
  ring

private theorem term_step (K a : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (term K a (j+1)) ((a-1)*term K a (j+1) s + term K a j s) s := by
  have he := (((hasDerivAt_id' s).sub_const K).const_mul (a-1)).exp
  have hp := ((hasDerivAt_id' s).fun_pow (j+1)).div_const ((j+1).factorial:ℝ)
  convert he.fun_mul hp using 1 <;> try rfl
  unfold term
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have := Nat.factorial_pos j
  field_simp

theorem Q_step (K a : ℝ) (j : ℕ) :
    (a-1) * Q K a (j+1) + Q K a j = K^(j+1)/(j+1).factorial := by
  have hc := ((term_cont K a (j+1)).intervalIntegrable (μ := MeasureTheory.volume) 0 K).const_mul (a-1)
  have hd := (term_cont K a j).intervalIntegrable (μ := MeasureTheory.volume) 0 K
  rw [Q,Q,← integral_const_mul,← integral_add hc hd,
    integral_eq_sub_of_hasDerivAt (f := term K a (j+1)) (fun s _ => term_step K a j s) (hc.add hd)]
  simp [term]

theorem short_reduce {k : ℕ} {u z c q : ℝ} (ha : u ≤ tilt k) (he : exp (-u) ≤ z)
    (hk : exp (-(k:ℝ)) ≤ c) (hq : Q k u (k-1) ≤ q)
    (hp : 0 ≤ countPart k z + q) (hc : c * (countPart k z + q) < 0.212) :
    M k (tilt k) < 0.212 := by
  refine (M_anti ha).trans_lt ?_
  rw [factored]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (countPart_mono k (Real.exp_pos _).le he) hq) (Real.exp_pos _).le).trans_lt
    ((mul_le_mul_of_nonneg_right hk hp).trans_lt hc)

end SelectionStop

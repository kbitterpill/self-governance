import BudgetEnvelope

/-! A guard depending on a single opponent action, with common rational
parameter z. The loading threshold is twice the desired final fraction.
The construction does not require a power to be compared approximately. -/
noncomputable section
namespace Bilateral

def load (j : ℕ) : ℝ := (1/14 : ℝ)^j
def test (c r z s : ℝ) := c-1/40+r/20+s*(1-z*r)/100
def code (b w s : ℝ) := b+w*s
def price (c b w : ℝ) (n : ℕ) := 1/col c (code b w (2*load n))

theorem positive_load (j : ℕ) : 0<load j := by unfold load;positivity

theorem order (j n : ℕ) :
    (j<n → 2*load n<load j) ∧ (n≤j → load j<2*load n) := by
  constructor
  · intro h
    have p := positive_load j
    have eq : load (j+1)=load j/14 := by unfold load;rw [pow_succ];ring
    have weak : load n≤load (j+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    linarith
  · intro h
    have p := positive_load n
    have weak : load j≤load n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    linarith

theorem load_cases (c b w : ℝ) (w0 : 0<w) (n j : ℕ)
    (hp : 0<col c (code b w (2*load n))) :
    let z := price c b w n
    let x := code b w (load j)
    (test c (col c x) z 1 ≤ x ↔ j<n) ∧
    (test c (col c x) z (-1) ≤ x ↔ n≤j) := by
  dsimp
  have shift (s : ℝ) :
      (test c (col c (code b w (load j))) (price c b w n) s - code b w (load j)) *
         col c (code b w (2*load n)) =
         s*w*(2*load n-load j)/5 := by
    unfold test price
    field_simp
    unfold col code
    ring
  rcases lt_or_ge j n with h|h
  · have neg := (order j n).1 h
    have inequality := mul_neg_of_pos_of_neg w0 (sub_neg.mpr neg)
    have A : test c (col c (code b w (load j))) (price c b w n) 1 < code b w (load j) := by
      apply sub_neg.mp
      by_contra! bad
      linarith only [shift 1,inequality,mul_nonneg bad hp.le]
    have B : code b w (load j) < test c (col c (code b w (load j))) (price c b w n) (-1) := by
      apply sub_pos.mp
      by_contra! bad
      linarith only [shift (-1),inequality,mul_nonpos_of_nonpos_of_nonneg bad hp.le]
    exact ⟨iff_of_true A.le h,iff_of_false (not_le.mpr B) (not_le.mpr h)⟩
  · have pos := (order j n).2 h
    have inequality := mul_pos w0 (sub_pos.mpr pos)
    have A : code b w (load j) < test c (col c (code b w (load j))) (price c b w n) 1 := by
      apply sub_pos.mp
      by_contra! bad
      linarith only [shift 1,inequality,mul_nonpos_of_nonpos_of_nonneg bad hp.le]
    have B : test c (col c (code b w (load j))) (price c b w n) (-1) < code b w (load j) := by
      apply sub_neg.mp
      by_contra! bad
      linarith only [shift (-1),inequality,mul_nonneg bad hp.le]
    exact ⟨iff_of_false (not_le.mpr A) (not_lt.mpr h),iff_of_true B.le h⟩

theorem test_at_zero (c z t s : ℝ) : test c 0 z s=test c 0 t s := by unfold test;ring

theorem position (x d0 : ℝ) (x0 : 0<x) (d1 : d0≤5/7) : d0*x < x := by nlinarith

theorem low_pay (c r s a w x : ℝ)
    (hc : c≤481/1000) (hs : |s|≤7) (a0 : 0≤a)
    (r1 : r≤1) (hi : w≤1)
    (g : x≤proOne a s c r+w/16) : x<3/5 := by
  obtain ⟨hs1,hs2,_⟩ := width s hs
  have mx : (1-s/16)/20*(r-1/2)≤23/640 := by
    linarith only [hs2,mul_le_mul_of_nonneg_left r1 hs1.le]
  unfold proOne at g
  linarith

theorem support_gap (x y : ℝ) (low : x≤3/5) (upper : y≤2) : 20*x+y≤14 := by linarith
theorem normalization :
    (2/600000:ℝ) < (1-1/16)/(20*10060) := by norm_num

end Bilateral

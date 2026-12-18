import StoppedDual

/-!
# Constructing an equal-probability test law

An affine bound on the one-period reward is available at every state.
The lower envelope is increasing and concave. Its successive increments
on a uniform grid, with the zeroth value set to zero, are the rewards.
-/

open Finset
noncomputable section
namespace SelectionStop.Potential

variable (D : Potential)

/-- If the acceptance probability is q, this is the largest immediate
reward compatible with the proposed continuation values at this state. -/
def line (j r : ℕ) (q : ℝ) :=
  D.V (j+1) (r+1) - D.V (j+1) r + q*(D.V (j+1) r-D.V j r)

theorem line_nonneg (j r : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ D.line j r q :=
  add_nonneg (sub_nonneg.mpr (D.time _ _))
    (mul_nonneg hq (sub_nonneg.mpr (D.slots _ _)))

theorem line_mono (j r : ℕ) : Monotone (D.line j r) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (D.slots _ _))) _

private def states (k n : ℕ) := range (k+1) ×ˢ range (n+1)

private theorem states_nonempty (k n : ℕ) : (states k n).Nonempty :=
  ⟨(0,0),by simp [states]⟩

def envelope (k n : ℕ) (q : ℝ) :=
  (states k n).inf' (states_nonempty k n) (fun s => D.line s.1 s.2 q)

theorem envelope_le {k n j r : ℕ} (hj : j ≤ k) (hr : r ≤ n) (q : ℝ) :
    D.envelope k n q ≤ D.line j r q :=
  Finset.inf'_le (fun s : ℕ × ℕ => D.line s.1 s.2 q)
    (show (j,r) ∈ states k n by simp [states,hj,hr])

theorem envelope_nonneg (k n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ D.envelope k n q :=
  Finset.le_inf' _ _ (fun _ _ => D.line_nonneg _ _ hq)

theorem envelope_mono (k n : ℕ) : Monotone (D.envelope k n) := by
  intro q q' h
  apply Finset.le_inf'
  intro s hs
  exact (Finset.inf'_le (fun x => D.line x.1 x.2 q) hs).trans (D.line_mono _ _ h)

def cumulative (k n m i : ℕ) : ℝ :=
  if i=0 then 0 else D.envelope k n ((i:ℝ)/m)

theorem cum_zero (k n m : ℕ) : D.cumulative k n m 0 = 0 := by simp [cumulative]

theorem cum_succ (k n m i : ℕ) :
    D.cumulative k n m (i+1) = D.envelope k n (((i:ℝ)+1)/m) := by simp [cumulative]

theorem cum_le {k n j r : ℕ} (hj : j ≤ k) (hr : r ≤ n) (m i : ℕ) :
    D.cumulative k n m i ≤ D.line j r ((i:ℝ)/m) := by
  unfold cumulative
  split
  · exact D.line_nonneg _ _ (by positivity)
  · exact D.envelope_le hj hr _

theorem cum_nonneg (k n m i : ℕ) : 0 ≤ D.cumulative k n m i := by
  unfold cumulative
  split
  · exact le_rfl
  · exact D.envelope_nonneg _ _ (by positivity)

/-- Each of the m labels has probability 1/m. Label zero carries
the largest reward, including any height concentrated near rank zero. -/
def reward (k n m i : ℕ) := (m:ℝ)*(D.cumulative k n m (i+1)-D.cumulative k n m i)

theorem reward_nonneg (k n m i : ℕ) : 0 ≤ D.reward k n m i := by
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  rw [cum_succ]
  by_cases h : i=0
  · rw [h,cum_zero]
    exact D.envelope_nonneg _ _ (by positivity)
  · rw [cumulative, if_neg h]
    exact D.envelope_mono k n (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem reward_anti (k n m : ℕ) : Antitone (D.reward k n m) := by
  apply antitone_nat_of_succ_le
  intro i
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  obtain ⟨⟨j,r⟩,hs,he⟩ := Finset.exists_mem_eq_inf' (states_nonempty k n)
    (fun s => D.line s.1 s.2 (((i:ℝ)+1)/m))
  have h1 : D.cumulative k n m (i+1) = D.line j r (((i:ℝ)+1)/m) := by
    rw [cum_succ]
    exact he
  simp only [states,mem_product,mem_range,Nat.lt_succ_iff] at hs
  have h0 := D.cum_le hs.1 hs.2 m i
  have h2 := D.cum_le hs.1 hs.2 m (i+1+1)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at h2
  simp only [line,div_eq_mul_inv] at h0 h1 h2
  linarith only [h0,h1,h2]

theorem reward_sum (k n m l : ℕ) :
    ∑ i ∈ range l, D.reward k n m i = (m:ℝ)*D.cumulative k n m l := by
  unfold reward
  rw [← mul_sum,sum_range_sub,cum_zero,sub_zero]

private theorem max_prefix {f : ℕ → ℝ} (h : Antitone f) (m : ℕ) :
    ∃ l ≤ m, (∑ i ∈ range m, max 0 (f i)) = ∑ i ∈ range l, f i := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ m ih =>
    rcases le_total 0 (f m) with hm|hm
    · refine ⟨m+1,le_rfl, sum_congr rfl ?_⟩
      intro i hi
      exact max_eq_right (hm.trans (h (Nat.le_of_lt_succ (mem_range.mp hi))))
    · obtain ⟨l,hl,he⟩ := ih
      exact ⟨l,by omega,by rw [sum_range_succ,max_eq_left hm,add_zero,he]⟩

/-- A one-step Bellman bound on these explicit rewards. -/
theorem bellman_sum {k n j r : ℕ} (hj : j ≤ k) (hr : r ≤ n) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range m, max (D.V (j+1) r) (D.reward k n m i+D.V j r) ≤
      (m:ℝ)*D.V (j+1) (r+1) := by
  let δ := D.V (j+1) r-D.V j r
  have he (i : ℕ) : max (D.V (j+1) r) (D.reward k n m i+D.V j r) =
      D.V (j+1) r + max 0 (D.reward k n m i-δ) := by
    rw [← max_add_add_left, add_zero]
    unfold δ
    congr 1
    ring
  obtain ⟨l,_,hl⟩ := max_prefix (f := fun i => D.reward k n m i-δ)
    (fun _ _ h => sub_le_sub (D.reward_anti k n m h) le_rfl) m
  simp only [he,sum_add_distrib,hl,sum_sub_distrib,reward_sum,sum_const,card_range,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (D.cum_le hj hr m l) (Nat.cast_nonneg (α := ℝ) m)
  unfold line at hh
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at hh
  unfold δ
  linarith only [hh]

end SelectionStop.Potential

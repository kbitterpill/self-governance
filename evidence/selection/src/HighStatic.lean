import HighBellman

/-!
# The static rule

At success rate q, the top fraction q contributes its partial
expectation divided by q at each success, up to the capacity.
The Bellman recursion proves this lower bound including the endpoints.
-/

open Finset Real Selection.Midpoint SelectionUrn
noncomputable section
namespace SelectionHigh

theorem count_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ binCount n k p := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  unfold binCount binExpectation binMass
  exact sum_nonneg (fun _ _ => by positivity)

theorem count_slots (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    binCount n k p ≤ k := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  calc
    _ ≤ Beta.bern n (fun _ => (k:ℝ)) p := by
      unfold binCount binExpectation Beta.bern
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left k i))
      unfold binMass
      positivity
    _ = _ := Beta.bern_const n _ p

theorem count_step (n k : ℕ) (q : ℝ) :
    binCount (n+1) (k+1) q =
      q*(1+binCount n k q) + (1-q)*binCount n (k+1) q := by
  rw [binCount,bin_rec]
  have he : (fun i : ℕ => (↑(min (k+1) (i+1)):ℝ)) =
      (fun i => (1:ℝ)+(min k i:ℕ)) := by
    funext i
    rw [min_add_add_right,Nat.cast_add,Nat.cast_one,add_comm]
  rw [he]
  have hh : binExpectation n q (fun i => 1+(↑(min k i):ℝ)) = 1+binCount n k q := by
    have ht : binExpectation n q (fun _ => 1) = 1 := Beta.bern_const n 1 q
    unfold binExpectation at ht
    unfold binCount binExpectation
    simp only [mul_add,sum_add_distrib]
    rw [ht]
  rw [hh]
  rfl

theorem static_value (D : Layers) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (n k : ℕ) :
    binCount n k q * (reward D q / q) ≤ D.value n k := by
  induction n generalizing k with
  | zero =>
    simp [binCount,binExpectation,binMass]
  | succ n ih =>
    cases k with
    | zero =>
      simp [binCount,binExpectation]
    | succ k =>
      rw [count_step]
      refine le_trans ?_ (threshold_step D n k q)
      have h1 := mul_le_mul_of_nonneg_left (ih k) hq.le
      have h2 := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hu)
      have h3 : q*(reward D q / q) = reward D q := mul_div_cancel₀ _ hq.ne'
      linarith only [h1,h2,h3]

theorem static_coverage (D : Layers) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (n k : ℕ) :
    D.layerSum (fun p => binCount n k q * (min q p / q)) ≤ D.value n k := by
  refine le_trans (le_of_eq ?_) (static_value D hq hu n k)
  unfold reward Layers.layerSum
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem static_scalar {k n : ℕ} (hk : 0 < k) (h : k ≤ n)
    {c : ℝ} (hc : c*k ≤ binCount n k ((k:ℝ)/n))
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    c * Beta.benchmark n k p ≤ binCount n k ((k:ℝ)/n) *
      (min ((k:ℝ)/n) p / ((k:ℝ)/n)) := by
  have hn : 0 < n := by omega
  let q := (k:ℝ)/n
  have hq : 0 < q := by unfold q; positivity
  have hu : q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  have hm := count_nonneg n k (show q ∈ Set.Icc (0:ℝ) 1 from ⟨hq.le,hu⟩)
  have hs : binCount n k p ≤ (k:ℝ)*(min q p / q) := by
    have hv : (k:ℝ)/q = n := by unfold q; field_simp
    rcases le_total q p with hh|hh
    · rw [min_eq_left hh,div_self hq.ne',mul_one]
      exact count_slots n k hp
    · rw [min_eq_right hh,← mul_div_assoc,mul_comm (k:ℝ) p,mul_div_assoc,hv,mul_comm]
      exact bin_le_mean n k hp
  have hw : c ≤ binCount n k q/k := (le_div_iff₀ (by positivity)).mpr hc
  calc
    _ ≤ binCount n k q/k * binCount n k p :=
      mul_le_mul_of_nonneg_right hw (count_nonneg n k hp)
    _ ≤ binCount n k q/k * (k*(min q p/q)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]

/-- Any coefficient bounded by B(k/n)/k is achievable on all finite
laws, with no restriction on the number of rejections. -/
theorem static_compare {ι : Type*} [Fintype ι] (D : Law ι) {k n : ℕ}
    (hk : 0 < k) (h : k ≤ n) {c : ℝ} (hc : c*k ≤ binCount n k ((k:ℝ)/n)) :
    c*D.prophet n k ≤ D.online n k := by
  have hn : 0 < n := by omega
  have hq : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  exact weighted_compare D (fun _ hp => static_scalar hk h hc hp)
    (static_coverage _ (by positivity) hq n k)

end SelectionHigh

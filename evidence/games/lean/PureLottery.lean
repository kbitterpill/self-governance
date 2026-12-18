import PathDraw

noncomputable section
namespace PublicPath.Draw
open Finset
variable {S : Type} [Fintype S] (d : Draw S)

theorem mean_lower {u : S → ℝ} {c : ℝ}
    (h : ∀ s, 0 < d.w s → c ≤ u s) : c ≤ d.mean u := by
  rw [← d.mean_const c]
  apply sum_le_sum
  intro i _
  rcases (d.nonneg i).eq_or_lt with eq|lt
  · simp [← eq]
  · exact mul_le_mul_of_nonneg_left (h i lt) lt.le

theorem mean_upper {u : S → ℝ} {c : ℝ}
    (h : ∀ s, 0 < d.w s → u s ≤ c) : d.mean u ≤ c := by
  calc
    d.mean u ≤ d.mean (fun _ => c) := by
      apply sum_le_sum
      intro i _
      rcases (d.nonneg i).eq_or_lt with eq|lt
      · simp [← eq]
      · exact mul_le_mul_of_nonneg_left (h i lt) lt.le
    _ = c := d.mean_const _

theorem mean_linear (u v : S → ℝ) (r t c : ℝ) :
    d.mean (fun i => r*u i + t*v i + c) = r*d.mean u + t*d.mean v+c := by
  have h : d.mean (fun i => r*u i + t*v i + c) =
      r*d.mean u+t*d.mean v+d.mean (fun _ => c) := by
    unfold mean
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h,d.mean_const]

theorem on_bottom {u : S → ℝ} {c : ℝ}
    (hu : ∀ s, 0 < d.w s → c ≤ u s)
    (h : d.mean u = c) {j : S} (hj : 0 < d.w j) : u j = c := by
  have h' : d.mean (fun i => -u i) = -c := by
    simpa [mean,mul_neg] using congrArg Neg.neg h
  have eq := d.on_top (fun i hi => neg_le_neg (hu i hi)) h' hj
  exact neg_injective eq

theorem exists_small (u : S → ℝ) : ∃ i, 0 < d.w i ∧ u i ≤ d.mean u := by
  by_contra! h
  have low : ∀ i, 0 < d.w i → d.mean u ≤ u i := fun i hi => (h i hi).le
  obtain ⟨i,hi⟩ := d.exists_positive
  exact ne_of_gt (h i hi) (d.on_bottom low rfl hi)

theorem abs_mean {u : S → ℝ} {c : ℝ}
    (h : ∀ s, 0 < d.w s → |u s| ≤ c) : |d.mean u| ≤ c :=
  abs_le.mpr ⟨d.mean_lower fun i hi => (abs_le.mp (h i hi)).1,
               d.mean_upper fun i hi => (abs_le.mp (h i hi)).2⟩

theorem jensen {x v : S → ℝ} {e : ℝ}
    (h : ∀ i, 0 < d.w i → x i ^ 2 - v i ≤ e) :
    d.mean x ^ 2 - d.mean v ≤ e := by
  have p : -e ≤ d.mean (fun i => 1*v i+(-2*d.mean x)*x i + (d.mean x)^2) := by
    apply d.mean_lower
    intro i hi
    linarith only [h i hi, sq_nonneg (x i - d.mean x)]
  rw [mean_linear] at p
  linarith only [p]

theorem point {x v : S → ℝ} {y : ℝ}
    (h : ∀ i, 0 < d.w i → x i ^ 2 ≤ v i)
    (hx : d.mean x = y) (hv : d.mean v = y^2)
    {i : S} (hi : 0 < d.w i) : x i = y ∧ v i = y^2 := by
  have p : d.mean (fun i => 1*v i+(-2*y)*x i+y^2) = 0 := by
    rw [mean_linear,hx,hv]
    ring
  have e := d.on_bottom (u:=fun i => 1*v i+(-2*y)*x i+y^2)
    (fun j hj => by linarith only [h j hj,sq_nonneg (x j-y)]) p hi
  have hx' : x i = y := by nlinarith only [h i hi,e]
  exact ⟨hx',by rw [hx'] at e; linarith only [e]⟩

end PublicPath.Draw

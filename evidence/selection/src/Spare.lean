import Horizon
noncomputable section
open Filter Topology Finset Selection.Midpoint Selection.Clock
namespace Selection.Horizons

variable {k n m : ℕ}

/-- With at least one slot per observation, all positive-mean laws attain one. -/
theorem ample (D : Law (Fin m)) (h : n ≤ k) : D.online n k = D.prophet n k := by
  have value (n k : ℕ) (h : n ≤ k) : D.layers.value n k = n * D.layers.field 0 := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [D.layers.update, D.layers.marginal_excess (by omega : n ≤ k),
          ih _ (by omega), Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have count (p : ℝ) : binCount n k p = (n:ℝ)*p := by
    have e := bin_affine n p 0
    rw [zero_add] at e
    rw [←e,binCount,binExpectation,binExpectation]
    apply sum_congr rfl
    intro i hi
    have le := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [min_eq_right (le.trans h),zero_add]
  rw [D.online_eq, value n k h, D.prophet_layers, Layers.field,Layers.layerSum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [D.layers.below_zero (mem_range.mp hi),sub_zero,count]
  ring

theorem ample_prophet (D : Law (Fin m)) (h : n ≤ k) :
    D.prophet n k = D.prophet n n := by
  rw [D.prophet_layers,D.prophet_layers,Layers.layerSum,Layers.layerSum]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [binCount,binCount,binExpectation,binExpectation]
  apply sum_congr rfl
  intro j hj
  have le := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [min_eq_right (le.trans h),min_eq_right le]

theorem spare (hn : 0 < n) (h : n ≤ k) : gamma k n = 1 := by
  have hp : 0 < certain.prophet n k := by
    rw [ample_prophet certain h]
    exact (show 0 < (n:ℝ) by positivity).trans_le (certain_prophet le_rfl)
  have ratio : (1:ℝ) ∈ ratios k n := by
    refine ⟨_,certain,hp,?_⟩
    rw [ample certain h,div_self hp.ne']
  apply le_antisymm (csInf_le (ratios_bounded k n) ratio)
  apply le_csInf ⟨1,ratio⟩
  rintro _ ⟨i,D,pos,rfl⟩
  rw [ample D h,div_self pos.ne']

theorem strict_spare (hk : 0 < k) (hn : 0 < n) (h : n ≤ k) : beta k < gamma k n := by
  rw [spare hn h]
  have bl := cost hk
  have c : 0 < √(k:ℝ)*(1-beta k) :=
    lt_trans (by positivity : (0:ℝ) < 0.153+0.060/√(k:ℝ)) bl
  exact sub_pos.mp (pos_of_mul_pos_right c (Real.sqrt_nonneg _))

theorem infimum_all (hk : 0 < k) (h : ∀ n, k ≤ n → compared k n) :
    sInf (gamma k '' Set.Ioi 0) = beta k := by
  have ne : (gamma k '' Set.Ioi 0).Nonempty := ⟨_,k,hk,rfl⟩
  have below : ∀ z ∈ gamma k '' Set.Ioi 0, beta k ≤ z := by
    rintro _ ⟨n,hn,rfl⟩
    rcases le_total n k with hl|hr
    · exact (strict_spare hk hn hl).le
    · exact (positive_gap hk hr (h n hr)).le
  refine le_antisymm (ge_of_tendsto (convergence hk h) ?_) (le_csInf ne below)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact csInf_le ⟨beta k,fun _ hz => below _ hz⟩ ⟨n,hk.trans_le hn,rfl⟩

#print axioms spare
#print axioms infimum_all
end Selection.Horizons

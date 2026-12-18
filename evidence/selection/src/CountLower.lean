import CountLimit
import CountLog

/-!
# The crossing lies strictly above the capacity

The extra-trial gain is evaluated by the mean value theorem at a
strictly submodal parameter.
-/
open Real Set
noncomputable section
namespace SelectionCounts

theorem mass_deriv {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (mass n k) (mass n k p * ((k:ℝ)-n*p)/(p*(1-p))) p := by
  have hq := sub_pos.mpr h1
  have d := hasDerivAt_id' p
  have hd := ((d.fun_pow k).const_mul (n.choose k:ℝ)).fun_mul ((d.const_sub 1).fun_pow (n-k))
  have hp' : p^(k-1) = p^k/p := by
    rw [eq_div_iff hp.ne', ← pow_succ,Nat.sub_add_cancel hk]
  have hq' : (1-p)^(n-k-1) = (1-p)^(n-k)/(1-p) := by
    rw [eq_div_iff hq.ne',← pow_succ,Nat.sub_add_cancel (by omega)]
  convert hd using 1 <;> try rfl
  rw [hp',hq',Nat.cast_sub h.le]
  unfold mass
  field_simp
  ring

theorem mass_below_mode {n k : ℕ} (hk : 0 < k) (h : k < n)
    {p : ℝ} (hp : 0 < p) (hu : p < (k:ℝ)/n) :
    mass n k p < mass n k ((k:ℝ)/n) := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hm : (k:ℝ)/n < 1 := (div_lt_one hn').mpr (by exact_mod_cast h)
  obtain ⟨x,hx,hx'⟩ := mvt (f := mass n k)
    (g := fun x => mass n k x * ((k:ℝ)-n*x)/(x*(1-x))) hu
    (fun x h0 => mass_deriv hk h (hp.trans_le h0.1) (h0.2.trans_lt hm))
  have hx0 := hp.trans hx.1
  have hx1 := sub_pos.mpr (hx.2.trans hm)
  have hx2 : 0 < (k:ℝ)-n*x := sub_pos.mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hn').mp hx.2)
  have hx3 := mass_pos h.le hx0 (hx.2.trans hm)
  have hx4 := sub_pos.mpr hu
  exact sub_pos.mp (hx'.symm ▸ (by positivity))

theorem lower_step {n k : ℕ} (hk : 0 < k) (h : k < n) :
    cdf (n+1) k (rate (n+1) k k) < cdf n k (rate n k k) := by
  have hn : 0 < n := by omega
  have hp : 0 < (k:ℝ)/n := by positivity
  have hq : 0 < (k:ℝ)/((n:ℝ)+1) := by positivity
  have hu : (k:ℝ)/((n:ℝ)+1) < (k:ℝ)/n :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have he (m : ℕ) (_hm : 0 < m) : rate m k k = (k:ℝ)/m := by
    rw [rate,width,sub_add_cancel]
    field_simp
  rw [he n hn,he (n+1) (by omega),Nat.cast_add,Nat.cast_one]
  obtain ⟨p,hp',hx⟩ := mvt (f := cdf (n+1) k)
    (g := fun x => -((n:ℝ)+1)*mass n k x) hu (fun x _ => cdf_deriv_succ h.le x)
  rw [cdf_step h.le] at hx
  have hb := mul_lt_mul_of_pos_left (mass_below_mode hk h (hq.trans hp'.1) hp'.2) hp
  have hh : ((k:ℝ)/n-k/((n:ℝ)+1))*(-((n:ℝ)+1)*mass n k p) =
      -((k:ℝ)/n)*mass n k p := by
    field_simp
    ring
  rw [hh] at hx
  linarith only [hx,hb]

theorem gap_at_capacity {n k : ℕ} (hk : 0 < k) (h : k < n) :
    0 < gap n k k := by
  exact gap_pos_of_decrease h (by positivity) (fun _ hj => lower_step hk hj)

end SelectionCounts

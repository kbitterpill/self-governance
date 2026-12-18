import UrnStop

/-!
# Binomial expectations and their derivatives

The finite Bernstein polynomial is the expectation under n independent
Bernoulli draws. All differentiation here is polynomial, also at 0 and 1.
-/

open Finset
noncomputable section
namespace SelectionUrn.Beta

def mass (n j : ℕ) (p : ℝ) : ℝ :=
  (n.choose j:ℝ) * p^j * (1-p)^(n-j)

def bern (n : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), mass n j p * f j

/-- The expected number of usable successes in the binomial benchmark. -/
def benchmark (n k : ℕ) : ℝ → ℝ :=
  bern n (fun j => (min k j : ℕ))

def below (k j : ℕ) : ℝ := if j < k then 1 else 0

/-- The survivor of the beta law. -/
def survivor (n k : ℕ) : ℝ → ℝ := bern (n-1) (below k)

/-- The normalized beta(k,n-k) density on [0,1]. -/
def density (n k : ℕ) (p : ℝ) : ℝ := ((n:ℝ)-1) * mass (n-2) (k-1) p

private theorem mass_succ (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    mass (n+1) (j+1) p = p * mass n j p + (1-p)*mass n (j+1) p := by
  rcases hj.eq_or_lt with rfl | h
  · simp [mass, Nat.choose_succ_self, pow_succ, mul_comm]
  · unfold mass
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right,
      show n-j=n-(j+1)+1 by omega, pow_succ p, pow_succ (1-p)]
    ring

theorem bern_succ (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    bern (n+1) f p = p * bern n (fun j => f (j+1)) p + (1-p)*bern n f p := by
  have hz : mass (n+1) 0 p = (1-p)*mass n 0 p := by simp [mass, pow_succ, mul_comm]
  have ht : (∑ j ∈ range (n+1), mass n (j+1) p * f (j+1)) + mass n 0 p * f 0 = bern n f p := by
    rw [sum_range_succ]
    have he : mass n (n+1) p = 0 := by simp [mass, Nat.choose_succ_self]
    rw [he, zero_mul, add_zero, bern, sum_range_succ']
  change (∑ j ∈ range (n+1+1), mass (n+1) j p * f j) = _
  rw [sum_range_succ', hz, ← ht, mul_add (1-p), ← mul_assoc, ← add_assoc]
  congr 1
  unfold bern
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mass_succ n j (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

theorem bern_sub (n : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    bern n (fun j => f j - g j) p = bern n f p - bern n g p := by
  simp only [bern, mul_sub, sum_sub_distrib]

theorem bern_const (n : ℕ) (c p : ℝ) : bern n (fun _ => c) p = c := by
  induction n with
  | zero => simp [bern, mass]
  | succ n ih => rw [bern_succ, ih]; ring

theorem bern_zero (n : ℕ) (f : ℕ → ℝ) : bern n f 0 = f 0 := by
  induction n with
  | zero => simp [bern, mass]
  | succ n ih => simp [bern_succ, ih]

theorem bern_one (n : ℕ) (f : ℕ → ℝ) : bern n f 1 = f n := by
  induction n generalizing f with
  | zero => simp [bern, mass]
  | succ n ih => simp [bern_succ, ih]

theorem bern_spike {n j : ℕ} (hj : j ≤ n) (p : ℝ) :
    bern n (fun i => if i = j then 1 else 0) p = mass n j p := by
  unfold bern
  simp [mul_ite, mem_range.mpr (show j < n+1 by omega)]

theorem bern_deriv (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (bern (n+1) f)
      (((n:ℝ)+1) * bern n (fun j => f (j+1) - f j) p) p := by
  induction n generalizing f with
  | zero =>
    have he : bern 1 f = fun x => x*f 1 + (1-x)*f 0 := by
      funext x
      rw [bern_succ 0]
      simp [bern,mass]
    rw [he]
    have hd := ((hasDerivAt_id' p).mul_const (f 1)).fun_add
      (((hasDerivAt_id' p).const_sub 1).mul_const (f 0))
    convert hd using 1 <;> try rfl
    simp [bern,mass,sub_eq_add_neg]
  | succ n ih =>
    let g := fun j => f (j+1)
    have he : bern (n+1+1) f =
        fun x => x*bern (n+1) g x + (1-x)*bern (n+1) f x := funext (bern_succ (n+1) f)
    rw [he]
    have hd := ((hasDerivAt_id' p).fun_mul (ih g)).fun_add
      (((hasDerivAt_id' p).const_sub 1).fun_mul (ih f))
    convert hd using 1 <;> try rfl
    have hdiff : bern (n+1) g p - bern (n+1) f p =
        p * bern n (fun j => g (j+1) - g j) p +
        (1-p) * bern n (fun j => f (j+1) - f j) p := by
      rw [← bern_sub, bern_succ]
    rw [Nat.cast_add, Nat.cast_one, bern_succ n (fun j => f (j+1)-f j)]
    unfold g at *
    linear_combination -hdiff

theorem benchmark_deriv {n : ℕ} (hn : 0 < n) (k : ℕ) (p : ℝ) :
    HasDerivAt (benchmark n k) (n * survivor n k p) p := by
  have hf : (fun j : ℕ => (↑(min k (j+1)):ℝ) - (min k j:ℕ)) = below k := by
    funext j
    by_cases hj : j < k
    · simp [below, hj, min_eq_right hj.le]
    · simp [below, hj, min_eq_left (show k ≤ j by omega), min_eq_left (show k ≤ j+1 by omega)]
  have hd := bern_deriv (n-1) (fun j => (min k j:ℕ)) p
  rw [hf, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at hd
  exact hd

theorem survivor_deriv {n k : ℕ} (hk : 0 < k) (h : k < n) (p : ℝ) :
    HasDerivAt (survivor n k) (-density n k p) p := by
  have hf : (fun j => below k (j+1) - below k j) =
      fun j => 0 - (if j=k-1 then (1:ℝ) else 0) := by
    funext j
    unfold below
    split_ifs <;> norm_num <;> omega
  have hd := bern_deriv (n-2) (below k) p
  rw [hf, bern_sub, bern_const, bern_spike (by omega),
      show n-2+1=n-1 by omega, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      show (n:ℝ)-2+1=(n:ℝ)-1 by ring, zero_sub,mul_neg] at hd
  exact hd

end SelectionUrn.Beta

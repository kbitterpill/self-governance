import FiniteGuarantee

/-!
# A finite law with the prescribed positive layers

Every transformed law in the comparison has strictly positive layer
heights, even when its corresponding probability is zero. Include an
atom for each cumulative level, even if that atom has zero mass.
-/

noncomputable section
open Finset Selection.Midpoint

namespace Selection.Clock

def Valid (n k : ℕ) (γ : ℝ) : Prop :=
  ∀ m : ℕ, ∀ D : Law (Fin m), γ * D.prophet n k ≤ D.online n k

def canonical (E : Layers) : Law (Fin (E.size+1)) where
  weight i := E.mass i
  reward i := E.base i
  weight_nn i := E.mass_nonneg (Nat.le_of_lt_succ i.isLt)
  reward_nn i := E.base_nonneg (Nat.le_of_lt_succ i.isLt)
  total := (Fin.sum_univ_eq_sum_range E.mass (E.size+1)).trans E.mass_sum

private theorem count_upper (E : Layers) : (canonical E).count ≤ E.size := by
  have h0 : 0 ∈ univ.image (canonical E).reward :=
    mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, mem_univ _, E.base_zero⟩
  have h : (canonical E).levels.card ≤ E.size+1 := by
    rw [Law.levels, insert_eq_of_mem h0]
    exact card_image_le.trans (by simp)
  unfold Law.count
  omega

private theorem index_id {E : Layers} (hp : ∀ r < E.size, 0 < E.height r)
    (i : Fin (E.size+1)) : (canonical E).index i = i.val := by
  let f (x : Fin (E.size+1)) : Fin (E.size+1) :=
    ⟨(canonical E).index x,
      Nat.lt_succ_of_le (((canonical E).index_le x).trans (count_upper E))⟩
  have hmono : StrictMono (fun x : Fin (E.size+1) => E.base x.val) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    change E.base j.val < E.base (j.val+1)
    rw [E.base_succ]
    exact lt_add_of_pos_right _ (hp j.val j.isLt)
  have hs : StrictMono f := by
    intro x y hxy
    change (canonical E).index x < (canonical E).index y
    by_contra! h
    have hle := (canonical E).level_le h ((canonical E).index_le x)
    rw [(canonical E).level_index y, (canonical E).level_index x] at hle
    exact (not_lt_of_ge hle) (hmono hxy)
  have hf : f i = i := le_antisymm (hs.dual.id_le i) (hs.id_le i)
  exact congrArg Fin.val hf

private theorem count_eq {E : Layers} (hp : ∀ r < E.size, 0 < E.height r) :
    (canonical E).count = E.size := by
  have h := (canonical E).index_le ⟨E.size, Nat.lt_succ_self _⟩
  rw [index_id hp] at h
  exact le_antisymm (count_upper E) h

private theorem level_eq {E : Layers} (hp : ∀ r < E.size, 0 < E.height r)
    {i : ℕ} (hi : i ≤ E.size) : (canonical E).level i = E.base i := by
  have h := (canonical E).level_index ⟨i,Nat.lt_succ_of_le hi⟩
  rw [index_id hp] at h
  exact h

private theorem rank_eq {E : Layers} (hp : ∀ r < E.size, 0 < E.height r)
    {r : ℕ} (hr : r < E.size) : (canonical E).tailProb r = E.prob r := by
  rw [Law.tailProb]
  simp only [index_id hp]
  change (∑ i : Fin (E.size+1), if r < i.val then E.mass i.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if r < i then E.mass i else 0)]
  have hle : r+1 ≤ E.size+1 := by omega
  have hsum := E.mass_sum
  rw [← sum_range_add_sum_Ico _ hle] at hsum ⊢
  have hlow : (∑ i ∈ range (r+1), E.mass i) = 1-E.prob r := by
    unfold Layers.mass
    rw [sum_range_sub' E.tailMass]
    simp [Layers.tailMass,hr]
  have hzero : (∑ i ∈ range (r+1), if r < i then E.mass i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [hlow] at hsum
  rw [hzero,zero_add]
  calc
    _ = ∑ i ∈ Ico (r+1) (E.size+1), E.mass i := by
      apply sum_congr rfl
      intro i hi
      exact if_pos (mem_Ico.mp hi).1
    _ = _ := by linarith only [hsum]

theorem canonical_sum {E : Layers} (hp : ∀ r < E.size, 0 < E.height r) (B : ℝ → ℝ) :
    (canonical E).layers.layerSum B = E.layerSum B := by
  rw [Law.layerSum_eq, count_eq hp]
  apply sum_congr rfl
  intro r hr
  have h := mem_range.mp hr
  have ep : (canonical E).fraction r = E.prob r := by
    have t := (canonical E).rank_eq (r := r)
      (show r < (canonical E).count by rw [count_eq hp]; exact h)
    rw [Law.base_level] at t
    exact t.symm.trans (rank_eq hp h)
  rw [ep,level_eq hp h,level_eq hp h.le,E.base_succ,add_sub_cancel_left]

theorem canonical_online (E : Layers) (n k : ℕ) :
    (canonical E).online n k = E.value n k := by
  induction n generalizing k with
  | zero => simp [Law.online]
  | succ n ih =>
    cases k with
    | zero => simp [Law.online]
    | succ k =>
      rw [Law.online, E.bellman]
      simp only [ih]
      exact Fin.sum_univ_eq_sum_range
        (fun i => E.mass i * max (E.value n (k+1)) (E.base i + E.value n k)) _

theorem Valid.layers {n k : ℕ} {γ : ℝ} (hg : Valid n k γ)
    {E : Layers} (hp : ∀ r < E.size, 0 < E.height r) :
    γ * E.layerSum (binCount n k) ≤ E.value n k := by
  have h := hg _ (canonical E)
  rw [Law.prophet_layers,canonical_sum hp,canonical_online] at h
  exact h

end Selection.Clock

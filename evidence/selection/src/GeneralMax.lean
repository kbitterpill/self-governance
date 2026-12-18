import ClockLaw
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The best subset on an arbitrary real sample

Selection is optional. The empty set is admissible at every capacity.
-/

open Finset
noncomputable section
namespace Selection.General

def options (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s => s.card ≤ k)

theorem options_mem {n k : ℕ} {s : Finset (Fin n)} : s ∈ options n k ↔ s.card ≤ k :=
  by simp [options]

theorem options_nonempty (n k : ℕ) : (options n k).Nonempty :=
  ⟨∅,options_mem.mpr (by simp)⟩

def best {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (options n k).sup' (options_nonempty n k) (fun s => ∑ i ∈ s, x i)

theorem best_ge {n k : ℕ} (x : Fin n → ℝ) {s : Finset (Fin n)} (h : s.card ≤ k) :
    (∑ i ∈ s, x i) ≤ best k x :=
  Finset.le_sup' (fun t : Finset (Fin n) => ∑ i ∈ t, x i) (options_mem.mpr h)

theorem best_witness {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    ∃ s : Finset (Fin n), s.card ≤ k ∧ best k x = ∑ i ∈ s, x i := by
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup' (options_nonempty n k)
    (fun t => ∑ i ∈ t, x i)
  exact ⟨s,options_mem.mp hs,he⟩

theorem best_greatest {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    IsGreatest {v | ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, x i) = v} (best k x) := by
  obtain ⟨s,hs,he⟩ := best_witness k x
  exact ⟨⟨s,hs,he.symm⟩,by rintro _ ⟨t,ht,rfl⟩; exact best_ge x ht⟩

theorem best_nonneg {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : 0 ≤ best k x := by
  simpa using best_ge (k := k) x (s := ∅) (by simp)

theorem best_mono {n : ℕ} (k : ℕ) {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) :
    best k x ≤ best k y := by
  obtain ⟨s,hs,he⟩ := best_witness k x
  rw [he]
  exact le_trans (sum_le_sum (fun i _ => h i)) (best_ge y hs)

theorem best_pospart {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    best k (fun i => max (x i) 0) = best k x := by
  apply le_antisymm _ (best_mono k (fun _ => le_max_left _ _))
  obtain ⟨s,hs,he⟩ := best_witness k (fun i => max (x i) 0)
  rw [he]
  have hh := best_ge x ((card_filter_le s (fun i => 0 ≤ x i)).trans hs)
  rw [sum_filter] at hh
  simpa only [max_def',ite_eq_iff] using hh

theorem best_le {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    best k x ≤ ∑ i, |x i| := by
  obtain ⟨s,_,he⟩ := best_witness k x
  rw [he]
  exact (sum_le_sum (fun i _ => le_abs_self (x i))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))

theorem best_sub {n : ℕ} (k : ℕ) (x y : Fin n → ℝ) :
    best k x - best k y ≤ ∑ i, |x i-y i| := by
  obtain ⟨s,hs,he⟩ := best_witness k x
  rw [he]
  refine (sub_le_sub_left (best_ge y hs) _).trans ?_
  rw [← sum_sub_distrib]
  exact (sum_le_sum (fun _ _ => le_abs_self _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))

theorem best_lipschitz {n : ℕ} (k : ℕ) (x y : Fin n → ℝ) :
    |best k x-best k y| ≤ ∑ i, |x i-y i| := by
  apply abs_sub_le_iff.mpr
  exact ⟨best_sub k x y,by simpa only [abs_sub_comm] using best_sub k y x⟩

theorem best_cont (n k : ℕ) : Continuous (best (n := n) k) := by
  let f := fun (s : Finset (Fin n)) (x : Fin n → ℝ) => ∑ i ∈ s, x i
  have h : best (n := n) k = (options n k).sup' (options_nonempty n k) f := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [h]
  exact Continuous.finset_sup' _ (fun s _ => by unfold f; fun_prop)

end Selection.General

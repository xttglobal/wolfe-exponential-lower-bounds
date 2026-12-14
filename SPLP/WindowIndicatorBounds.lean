/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowInsertion

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem two_pow_reverse_tail {n : ℕ} (i ν : Fin n) :
    1 + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j ∧ j ≤ ν),
      (2 : ℝ) ^ (ν.val - j.val)) = 2 ^ (ν.val - i.val) := by
  let S := Finset.univ.filter (fun j : Fin n => i < j ∧ j ≤ ν)
  have himage : S.image (fun j => ν.val - j.val) = Finset.range (ν.val - i.val) := by
    ext k
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def, Fin.le_def]
    constructor
    · rintro ⟨j, ⟨hij, hjν⟩, rfl⟩
      omega
    · intro hk
      have hjn : ν.val - k < n := by omega
      refine ⟨⟨ν.val - k, hjn⟩, ?_, ?_⟩ <;> dsimp <;> omega
  have hinj : Set.InjOn (fun j : Fin n => ν.val - j.val) S := by
    intro j hj k hk he
    have hj' := (Finset.mem_filter.mp hj).2.2
    have hk' := (Finset.mem_filter.mp hk).2.2
    apply Fin.ext
    change j.val ≤ ν.val at hj'
    change k.val ≤ ν.val at hk'
    change ν.val - j.val = ν.val - k.val at he
    omega
  have hs : (∑ j ∈ S, (2 : ℝ) ^ (ν.val - j.val)) =
      ∑ k ∈ Finset.range (ν.val - i.val), (2 : ℝ) ^ k := by
    rw [← himage, Finset.sum_image hinj]
  change 1 + (∑ j ∈ S, (2 : ℝ) ^ (ν.val - j.val)) = _
  rw [hs, two_pow_prefix]

/-- Backward substitution has no support above the right-hand-side maximum,
and a power-of-two majorant below it. -/
theorem indicator_solve_bound {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n))
    (ν : Fin n) (hmax : ∀ j ∈ W, j ≤ ν) (i : Fin n) :
    |F.solve (indicator W) i| ≤ if i ≤ ν then (2 : ℝ) ^ (ν.val - i.val) else 0 := by
  apply solve_majorant F (indicator W)
    (fun j => if j ≤ ν then (2 : ℝ) ^ (ν.val - j.val) else 0) ?_ i
  intro j
  by_cases hj : j ≤ ν
  · rw [if_pos hj]
    have hq : |indicator W j| ≤ 1 := by unfold indicator; split_ifs <;> norm_num
    have ht : (∑ r ∈ Finset.univ.filter (fun r : Fin n => j < r),
        if r ≤ ν then (2 : ℝ) ^ (ν.val - r.val) else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => j < r ∧ r ≤ ν),
          (2 : ℝ) ^ (ν.val - r.val) := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h1 : j < r <;> by_cases h2 : r ≤ ν <;> simp [h1, h2]
    rw [ht]
    exact (add_le_add hq le_rfl).trans (two_pow_reverse_tail j ν).le
  · have hjW : j ∉ W := fun hjW => hj (hmax j hjW)
    rw [if_neg hj]
    have ht : (∑ r ∈ Finset.univ.filter (fun r : Fin n => j < r),
        if r ≤ ν then (2 : ℝ) ^ (ν.val - r.val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hnr : ¬r ≤ ν := fun hrν => hj ((Finset.mem_filter.mp hr).2.le.trans hrν)
      simp [hnr]
    simp [indicator, hjW, ht]

theorem indicator_solve_above {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n))
    (ν : Fin n) (hmax : ∀ j ∈ W, j ≤ ν) (i : Fin n) (hi : ν < i) :
    F.solve (indicator W) i = 0 := by
  have hb := indicator_solve_bound F W ν hmax i
  rw [if_neg (not_le_of_gt hi)] at hb
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))

theorem indicator_solve_at_max {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n))
    (ν : Fin n) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) : F.solve (indicator W) ν = 1 := by
  have hs := F.solve_column (indicator W) ν
  have he : (∑ j, if ν ∈ F.row j then F.solve (indicator W) j else 0) =
      F.solve (indicator W) ν := by
    rw [Finset.sum_eq_single ν]
    · simp [F.diagonal]
    · intro j _ hj
      by_cases hr : ν ∈ F.row j
      · have hlt : ν < j := lt_of_le_of_ne (F.lower j ν hr) (Ne.symm hj)
        simp [hr, indicator_solve_above F W ν hmax j hlt]
      · simp [hr]
    · simp
  rw [he] at hs
  simpa [indicator, hν] using hs

theorem gamma_sum_denominator_bound {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n))
    (ν : Fin n) (hmax : ∀ j ∈ W, j ≤ ν) : 1 - gammaSum F W ≤ (2 : ℝ) ^ (ν.val + 1) := by
  have hsum : (∑ j ∈ W, (2 : ℝ) ^ j.val) ≤ ∑ t ∈ Finset.range (ν.val + 1), (2 : ℝ) ^ t := by
    have hi : W.image Fin.val ⊆ Finset.range (ν.val + 1) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax j hj))
    rw [← Finset.sum_image (f := fun t => (2 : ℝ) ^ t)
      (fun j _ k _ h => Fin.val_injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hi (fun t _ _ => by positivity)
  have hg : -gammaSum F W ≤ ∑ j ∈ W, (2 : ℝ) ^ j.val := by
    unfold gammaSum
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j _ => (neg_le_abs _).trans (gamma_pow_bound F j))
  have hp := two_pow_prefix (ν.val + 1)
  linarith

end
end SPLP.Window

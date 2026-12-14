/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.KelleyCounter

namespace SPLP.Kelley
noncomputable section
open scoped Classical

def componentModel {b : ℕ} (D : Fin (b + 1) → Set ℝ) (z : Space b) : ℝ :=
  ∑ j, sSup ((fun a => a * z j) '' D j)
def componentMaster {b : ℕ} (D : Fin (b + 1) → Set ℝ) (z : Space b) : ℝ :=
  ‖z‖ ^ 2 / 2 + componentModel D z
def firstSlopes (b : ℕ) : Fin (b + 1) → Set ℝ := fun _ => {1}
def secondSlopes (c : ℝ) (b : ℕ) : Fin (b + 1) → Set ℝ :=
  fun j => insert (slope c b (-start b) j) (firstSlopes b j)

theorem component_first (b : ℕ) (z : Space b) :
    componentMaster (firstSlopes b) z = master {start b} z := by
  simp [componentMaster, componentModel, firstSlopes, master, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]

theorem component_second (c : ℝ) (b : ℕ) (z : Space b) :
    componentModel (secondSlopes c b) z = nonsmooth c b z := by
  simp [componentModel, secondSlopes, firstSlopes, slope_negative_start,
    Set.image_insert_eq, nonsmooth, max_comm]

theorem component_count {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (∑ j : Fin (b + 1), (secondSlopes c b j).ncard) = 2 * (b + 1) := by
  have hj (j : Fin (b + 1)) : (secondSlopes c b j).ncard = 2 := by
    have hn : -(c ^ (j.val + 1)) ≠ (1 : ℝ) := by
      have := pow_nonneg hc (j.val + 1); linarith
    simp [secondSlopes, firstSlopes, slope_negative_start, hn]
  simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem component_separation {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (∀ z, componentMaster (firstSlopes b) (-start b) ≤ componentMaster (firstSlopes b) z) ∧
    (∀ z, componentMaster (firstSlopes b) z ≤ componentMaster (firstSlopes b) (-start b) → z = -start b) ∧
    (∀ z, componentModel (secondSlopes c b) z = nonsmooth c b z) ∧
    (∀ z, componentMaster (secondSlopes c b) 0 ≤ componentMaster (secondSlopes c b) z) ∧
    (∀ z, componentMaster (secondSlopes c b) z ≤ componentMaster (secondSlopes c b) 0 → z = 0) ∧
    (∑ j : Fin (b + 1), (secondSlopes c b j).ncard) = 2 * (b + 1) := by
  refine ⟨?_, ?_, component_second c b, ?_, ?_, component_count hc b⟩
  · simpa only [component_first] using (singleton_master (start b)).1
  · simpa only [component_first] using (singleton_master (start b)).2
  · simpa only [componentMaster, component_second, objective] using (objective_minimum hc b).1
  · simpa only [componentMaster, component_second, objective] using (objective_minimum hc b).2

/-- Both signs expose their scalar slopes strictly, so the first two
component queries have no ambiguity even before the zero tie convention. -/
theorem component_strict_queries {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (j : Fin (b + 1)) :
    -(c ^ (j.val + 1)) * start b j < start b j ∧
    (-start b) j < -(c ^ (j.val + 1)) * (-start b) j := by
  simp only [start_apply, PiLp.neg_apply, mul_one, mul_neg, neg_neg]
  have := pow_nonneg hc (j.val + 1)
  constructor <;> linarith

end
end SPLP.Kelley

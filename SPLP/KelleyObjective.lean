/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.KelleyDuality
import SPLP.CounterAccuracy
import SPLP.InputEncoding
import Mathlib.Analysis.Convex.Strong

namespace SPLP.Kelley
noncomputable section
open scoped Classical
abbrev Space (b : ℕ) := EuclideanSpace ℝ (Fin (b + 1))

def nonsmooth (c : ℝ) (b : ℕ) (z : Space b) : ℝ :=
  ∑ j, max (z j) (-(c ^ (j.val + 1)) * z j)
def objective (c : ℝ) (b : ℕ) (z : Space b) : ℝ := ‖z‖ ^ 2 / 2 + nonsmooth c b z
def start (b : ℕ) : Space b := Counter.vertex (Counter.widths 3 b) ∅
def slope (c : ℝ) (b : ℕ) (z : Space b) : Space b :=
  WithLp.toLp 2 (fun j => if 0 < z j then 1 else -(c ^ (j.val + 1)))

@[simp] theorem start_apply (b : ℕ) (j : Fin (b + 1)) : start b j = 1 := by
  simp [start, Counter.vertex]

theorem counter_start (c : ℝ) (b : ℕ) : Counter.vertex (Counter.widths c b) ∅ = start b := by
  ext j; simp [Counter.vertex]

theorem nonsmooth_convex (c : ℝ) (b : ℕ) : ConvexOn ℝ Set.univ (nonsmooth c b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a d ha hd had
  simp only [nonsmooth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x j) (-(c ^ (j.val + 1)) * x j)) ha,
      mul_le_mul_of_nonneg_left (le_max_left (y j) (-(c ^ (j.val + 1)) * y j)) hd]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_right (x j) (-(c ^ (j.val + 1)) * x j)) ha,
      mul_le_mul_of_nonneg_left (le_max_right (y j) (-(c ^ (j.val + 1)) * y j)) hd]

theorem objective_strongConvex (c : ℝ) (b : ℕ) : StrongConvexOn Set.univ 1 (objective c b) := by
  rw [strongConvexOn_iff_convex]
  have he : (fun z : Space b => objective c b z - (1 : ℝ) / 2 * ‖z‖ ^ 2) = nonsmooth c b := by
    funext z
    simp only [objective]
    ring
  rw [he]
  exact nonsmooth_convex c b

theorem term_nonneg {a z : ℝ} (ha : 0 ≤ a) : 0 ≤ max z (-a * z) := by
  rcases le_total 0 z with hz | hz
  · exact hz.trans (le_max_left _ _)
  · exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hz).trans (le_max_right _ _)

theorem nonsmooth_nonneg {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (z : Space b) : 0 ≤ nonsmooth c b z :=
  Finset.sum_nonneg (fun _ _ => term_nonneg (pow_nonneg hc _))

theorem objective_zero (c : ℝ) (b : ℕ) : objective c b 0 = 0 := by simp [objective, nonsmooth]

theorem objective_minimum {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (∀ z, objective c b 0 ≤ objective c b z) ∧
    (∀ z, objective c b z ≤ objective c b 0 → z = 0) := by
  rw [objective_zero]
  constructor
  · intro z; exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (nonsmooth_nonneg hc b z)
  · intro z hz
    have h := nonsmooth_nonneg hc b z
    change ‖z‖ ^ 2 / 2 + nonsmooth c b z ≤ 0 at hz
    have hn : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.mp hn

theorem coordinate_abs_le {c : ℝ} (hc : 1 ≤ c) (b : ℕ) (z : Space b) (j : Fin (b + 1)) :
    |z j| ≤ nonsmooth c b z := by
  have ha : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ hc
  apply le_trans _ (Finset.single_le_sum (f := fun i : Fin (b + 1) =>
    max (z i) (-(c ^ (i.val + 1)) * z i))
    (fun i _ => term_nonneg (pow_nonneg (by linarith : 0 ≤ c) _)) (Finset.mem_univ j))
  rcases le_total 0 (z j) with hz | hz
  · rw [abs_of_nonneg hz]; exact le_max_left _ _
  · rw [abs_of_nonpos hz]
    apply le_trans _ (le_max_right _ _)
    nlinarith

theorem slope_counter (c : ℝ) (b : ℕ) (z : Space b) :
    slope c b z = Counter.boxOracle c b (-z) := by
  ext j
  simp only [slope, PiLp.toLp_apply, Counter.boxOracle, Counter.vertex, Finset.mem_filter,
    Finset.mem_univ, true_and, PiLp.neg_apply, Counter.widths, Counter.width]
  by_cases hz : 0 < z j
  · rw [if_pos hz, if_neg (by linarith : ¬0 ≤ -z j)]; ring
  · rw [if_neg hz, if_pos (by linarith : 0 ≤ -z j)]; ring

theorem slope_support {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (z : Space b) :
    inner ℝ (slope c b z) z = nonsmooth c b z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, slope, nonsmooth]
  apply Finset.sum_congr rfl
  intro j _
  have ha := pow_nonneg hc (j.val + 1)
  change z j * (if 0 < z j then 1 else -(c ^ (j.val + 1))) = _
  split_ifs with hz
  · rw [max_eq_left (by nlinarith)]; ring
  · rw [max_eq_right (by nlinarith)]; ring

/-- The returned vector is an actual supporting slope; the plane passes
through the origin and is tight at the queried point, including zero ties. -/
theorem slope_subgradient {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (z x : Space b) :
    nonsmooth c b z + inner ℝ (slope c b z) (x - z) ≤ nonsmooth c b x := by
  rw [inner_sub_right, slope_support hc]
  suffices h : inner ℝ (slope c b z) x ≤ nonsmooth c b x by linarith
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, slope, nonsmooth]
  apply Finset.sum_le_sum
  intro j _
  change x j * (if 0 < z j then 1 else -(c ^ (j.val + 1))) ≤ _
  split_ifs
  · simp only [mul_one]; exact le_max_left _ _
  · simpa only [mul_comm] using le_max_right (x j) (-(c ^ (j.val + 1)) * x j)

theorem slope_start (c : ℝ) (b : ℕ) : slope c b (start b) = start b := by
  ext j; simp [slope]

theorem slope_negative_start (c : ℝ) (b : ℕ) (j : Fin (b + 1)) :
    slope c b (-start b) j = -(c ^ (j.val + 1)) := by simp [slope]

theorem objective_start {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    objective c b (start b) = 3 * (b + 1 : ℝ) / 2 := by
  have hn : ‖start b‖ ^ 2 = b + 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hh : nonsmooth c b (start b) = b + 1 := by
    unfold nonsmooth
    simp only [start_apply, mul_one]
    have h (j : Fin (b + 1)) : max (1 : ℝ) (-(c ^ (j.val + 1))) = 1 :=
      max_eq_left (by have := pow_nonneg hc (j.val + 1); linarith)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  rw [objective, hn, hh]
  ring

end
end SPLP.Kelley

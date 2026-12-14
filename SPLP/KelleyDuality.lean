/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FullCorrection

/-! Exact quadratic master duality for a finite collection of linear planes.
The square remainder gives both global optimality and uniqueness. -/
namespace SPLP.Kelley
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def model (H : Set E) (z : E) : ℝ := sSup ((fun v => inner ℝ v z) '' H)
def master (H : Set E) (z : E) : ℝ := ‖z‖ ^ 2 / 2 + model H z

theorem plane_le_model {H : Set E} (hf : H.Finite) {v : E} (hv : v ∈ H) (z : E) :
    inner ℝ v z ≤ model H z :=
  le_csSup (hf.image _).bddAbove (Set.mem_image_of_mem _ hv)

theorem hull_plane_le_model {H : Set E} (hf : H.Finite) {v : E}
    (hv : v ∈ convexHull ℝ H) (z : E) : inner ℝ v z ≤ model H z := by
  have h : convexHull ℝ H ⊆ {v | inner ℝ v z ≤ model H z} := by
    apply convexHull_min (fun v hv => plane_le_model hf hv z)
    intro x hx y hy a b ha hb hab
    change inner ℝ (a • x + b • y) z ≤ model H z
    simp only [inner_add_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    calc
      _ ≤ a * model H z + b * model H z := add_le_add h1 h2
      _ = model H z := by rw [← add_mul, hab, one_mul]
  exact h hv

theorem model_at_negative {H : Set E} (hf : H.Finite) (hne : H.Nonempty)
    {y : E} (hy : y ∈ convexHull ℝ H)
    (hopt : ∀ v ∈ H, ‖y‖ ^ 2 ≤ inner ℝ v y) :
    model H (-y) = -‖y‖ ^ 2 := by
  apply le_antisymm
  · apply csSup_le (hne.image _)
    rintro _ ⟨v, hv, rfl⟩
    simpa only [inner_neg_right, neg_le_neg_iff] using hopt v hv
  · simpa only [inner_neg_right, real_inner_self_eq_norm_sq] using hull_plane_le_model hf hy (-y)

theorem master_square_bound {H : Set E} (hf : H.Finite) {y : E}
    (hy : y ∈ convexHull ℝ H) (z : E) :
    ‖z + y‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 ≤ master H z := by
  have h := hull_plane_le_model hf hy z
  rw [real_inner_comm] at h
  rw [norm_add_sq_real]
  unfold master
  linarith

/-- The unique master solution is the negative of the retained-hull
minimum-norm point; the optimal model value is also explicit. -/
theorem master_duality {H : Set E} (hf : H.Finite) (hne : H.Nonempty)
    {y : E} (hy : y ∈ convexHull ℝ H)
    (hopt : ∀ v ∈ H, ‖y‖ ^ 2 ≤ inner ℝ v y) :
    model H (-y) = -‖y‖ ^ 2 ∧ master H (-y) = -‖y‖ ^ 2 / 2 ∧
    (∀ z, master H (-y) ≤ master H z) ∧
    (∀ z, master H z ≤ master H (-y) → z = -y) := by
  have hm := model_at_negative hf hne hy hopt
  have hv : master H (-y) = -‖y‖ ^ 2 / 2 := by simp only [master, norm_neg, hm]; ring
  refine ⟨hm, hv, ?_, ?_⟩
  · intro z
    have h := master_square_bound hf hy z
    rw [hv]
    nlinarith [sq_nonneg ‖z + y‖]
  · intro z hz
    have h := master_square_bound hf hy z
    rw [hv] at hz
    have hzero : ‖z + y‖ = 0 := by nlinarith [norm_nonneg (z + y)]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hzero)

@[simp] theorem model_singleton (u z : E) : model {u} z = inner ℝ u z := by
  simp [model]

theorem singleton_master (u : E) :
    (∀ z, master {u} (-u) ≤ master {u} z) ∧
    (∀ z, master {u} z ≤ master {u} (-u) → z = -u) :=
  (master_duality (Set.finite_singleton u) (Set.singleton_nonempty u)
    (subset_convexHull ℝ _ (Set.mem_singleton u))
    (by intro v hv; have he : v = u := hv; rw [he, real_inner_self_eq_norm_sq])).2.2

end
end SPLP.Kelley

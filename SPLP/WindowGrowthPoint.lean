/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGrowthCoordinates

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- The actual empty-insertion optimizer is the next literal window point,
after moving the last prefix coordinate to the front of the window. -/
theorem exponential_growth_point {c : ℝ} (hc : 10 ≤ c) (q n : ℕ) (F : Rows (Fin n)) :
    growthMap q n (enlargedPoint (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅) =
      point (prefixWidths c q) (windowWidths c q (n + 1)) F.grow := by
  have h := exponential_separated hc (q + 1) n
  have hp := enlarged_affine_minimum (prefixWidths c (q + 1)) h.window_ne F ∅
    (exponential_prefixSq_pos hc (Nat.succ_pos q)).ne' (by simp [gammaSum])
  have ht := isometry_affine_minimum (growthMap q n) _ _ hp.1 hp.2.1 hp.2.2
  rw [growth_family] at ht
  have hn := affine_minimum (prefixWidths c q) (exponential_separated hc q (n + 1)).window_ne F.grow
  exact hn.2.2 _ ht.1 (ht.2.1 _ hn.1)

/-- Growth carries the actual output of every legal correction to the next
literal state; this is not an assumed coordinate or projection certificate. -/
theorem exponential_minor_grow_next {c : ℝ} (hc : 10 ≤ c) (q n : ℕ) (F : Rows (Fin n)) :
    let d := prefixWidths c (q + 1)
    let e := windowWidths c (q + 1) n
    let p := enlargedFamily d e F ∅
    let w := insertionWarmWeights d e F
    (∃ u, MinorCorrection p Finset.univ w Finset.univ u 1 ∧
      growthMap q n (weightedPoint p Finset.univ u) =
        point (prefixWidths c q) (windowWidths c q (n + 1)) F.grow) ∧
    (∀ B u k, MinorCorrection p Finset.univ w B u k →
      B = Finset.univ ∧ k = 1 ∧ growthMap q n (weightedPoint p B u) =
        point (prefixWidths c q) (windowWidths c q (n + 1)) F.grow) := by
  have h := exponential_minor_grow hc (Nat.succ_pos q) n F
  constructor
  · obtain ⟨u, hu, hy⟩ := h.1
    exact ⟨u, hu, (congrArg (growthMap q n) hy).trans (exponential_growth_point hc q n F)⟩
  · intro B u k hr
    obtain ⟨hB, hk, hy⟩ := h.2 B u k hr
    exact ⟨hB, hk, (congrArg (growthMap q n) hy).trans (exponential_growth_point hc q n F)⟩

end
end SPLP.Window

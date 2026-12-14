/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowReplacement

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

theorem insertion_projected_projection (d : π → ℝ) {e : Fin n → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows (Fin n)) (W : Finset (Fin n)) (hQ : prefixSq d ≠ 0) (hW : gammaSum F W ≠ 1) :
    AffineProjectionOn (enlargedFamily d e F W) Finset.univ (insertionProjectedWeights d e F W) := by
  refine ⟨Residual.weights_sum _, ?_⟩
  simpa only [maintainedSet_univ, weightedPoint, insertionProjectedWeights, enlargedFamily,
    Residual.weights_combination, enlargedPoint] using (enlarged_affine_minimum d he F W hQ hW).2.1

theorem insertion_projection_unique (d : π → ℝ) {e : Fin n → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows (Fin n)) (W : Finset (Fin n)) (hQ : prefixSq d ≠ 0) (hW : gammaSum F W < 1)
    (hs : 0 < scale d e F) {z : Option (Option (Fin n)) → ℝ}
    (hz : AffineProjectionOn (enlargedFamily d e F W) Finset.univ z) :
    z = insertionProjectedWeights d e F W := by
  funext i
  apply projection_weights_eq (enlarged_independent d he F W hs hW) hz (Residual.weights_sum _) ?_ i
    (Finset.mem_univ _)
  simpa only [maintainedSet_univ, weightedPoint, insertionProjectedWeights, enlargedFamily,
    Residual.weights_combination, enlargedPoint] using (enlarged_affine_minimum d he F W hQ hW.ne).2.2

/-- Every legal correction run replaces exactly the maximum row and then
accepts the new window corral. The projection count is exactly two. -/
theorem exponential_minor_replace {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hW : gammaSum F W ≤ 0) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    let p := enlargedFamily d e F W
    let w := insertionWarmWeights d e F
    let S := Finset.univ \ {some (some ν)}
    let y := point d e (F.replace W ν hν hmax)
    (∃ u, MinorCorrection p Finset.univ w S u 2 ∧ weightedPoint p S u = y) ∧
    (∀ B u k, MinorCorrection p Finset.univ w B u k →
      B = S ∧ k = 2 ∧ weightedPoint p B u = y) := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  let p := enlargedFamily d e F W
  let w := insertionWarmWeights d e F
  let z := insertionProjectedWeights d e F W
  let θ := coefficients d e F ν / (coefficients d e F ν - oldProjectionWeights d e F W ν)
  let S : Finset (Option (Option (Fin n))) := Finset.univ \ {some (some ν)}
  have h := exponential_separated hc q n
  have hQ : prefixSq d ≠ 0 := by
    rw [prefixSq_widths]
    exact (Counter.prefixWidthSq_pos (by linarith : 0 ≤ c) hq).ne'
  have hs : 0 < scale d e F := exponential_scale_pos hc hq n F
  have hp : AffineIndependent ℝ p := enlarged_independent d h.window_ne F W hs (by linarith)
  have hproj : AffineProjectionOn p Finset.univ z := insertion_projected_projection d h.window_ne F W hQ (by linarith)
  have huniq : ∀ z', AffineProjectionOn p Finset.univ z' → z' = z := fun z' hz =>
    insertion_projection_unique d h.window_ne F W hQ (by linarith) hs hz
  have hstep := exponential_insertion_step hc hq n F W ν hW hν hmax
  have hneg : z (some (some ν)) < 0 := h.old_projection_at_max_neg F W ν
    (lt_of_le_of_ne h.square_nonneg (Ne.symm hQ)) hW hν hmax
  have hcorral : IsCorralAt (maintainedSet p S) (point d e (F.replace W ν hν hmax)) := by
    rw [replacement_survivor_set]
    exact exponential_isCorral hc q n _
  have htail := minorCorrection_at_corral hp hcorral (mixWeights w z θ)
  have hdel : AllowedDeletion Finset.univ (mixWeights w z θ) {some (some ν)} := by
    refine ⟨Finset.singleton_nonempty _, ?_, Or.inl (Finset.card_singleton _)⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstep.2.2.2 _).mpr rfl⟩
  constructor
  · obtain ⟨u, hrun, hpoint⟩ := htail.1
    exact ⟨u, MinorCorrection.delete hproj ⟨some (some ν), Finset.mem_univ _, hneg.le⟩
      hstep.2.2.1 hdel hrun, hpoint⟩
  · intro B u k run
    cases run with
    | accept hz hpos =>
      have heq := huniq _ hz
      have hh := hpos (some (some ν)) (Finset.mem_univ _)
      rw [heq] at hh
      linarith
    | @delete A w' z' θ' D B u k hz _ hstep' hdel' hnext =>
      have heq := huniq _ hz
      subst z'
      have hθ := hstep'.unique hstep.2.2.1 (fun _ _ => rfl)
      subst θ'
      have hD : D = {some (some ν)} := hdel'.unique_zero (fun i _ => hstep.2.2.2 i)
      subst D
      obtain ⟨hB, hk, hpoint⟩ := htail.2 B u k hnext
      exact ⟨hB, by omega, hpoint⟩

end
end SPLP.Window

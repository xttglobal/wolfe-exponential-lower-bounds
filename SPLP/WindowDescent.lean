/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRunStopping
import SPLP.WolfeAffineDescent

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem exponential_projection_norm_lt {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0) :
    ‖enlargedPoint (prefixWidths c q) (windowWidths c q n) F W‖ <
      ‖point (prefixWidths c q) (windowWidths c q n) F‖ := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  have h := exponential_separated hc q n
  have hQ := exponential_prefixSq_pos hc hq
  have hW' : gammaSum F W ≠ 1 := by linarith
  have hp := enlarged_affine_minimum d h.window_ne F W hQ.ne' hW'
  have hm : point d e F ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)) := by
    have hh := weightedPoint_mem_affineSpan (p := enlargedFamily d e F W)
      (A := Finset.univ) (insertion_warm_sum d e F)
    simpa only [maintainedSet_univ, insertion_warm_combination] using hh
  have hne : point d e F ≠ enlargedPoint d e F W := by
    intro he
    have hs := prefix_stationarity d e F
    rw [he, enlarged_prefix_stationarity d e F W hQ.ne' hW'] at hs
    have ht := exponential_scale_pos hc hq n F
    linarith
  by_contra hn
  exact hne (hp.2.2 _ hm (le_of_not_gt hn))

theorem exponential_minor_norm_lt {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0)
    {B : Finset (Option (Option (Fin n)))} {u : Option (Option (Fin n)) → ℝ} {m : ℕ}
    (run : MinorCorrection (enlargedFamily (prefixWidths c q) (windowWidths c q n) F W)
      Finset.univ (insertionWarmWeights (prefixWidths c q) (windowWidths c q n) F) B u m) :
    ‖weightedPoint (enlargedFamily (prefixWidths c q) (windowWidths c q n) F W) B u‖ <
      ‖point (prefixWidths c q) (windowWidths c q n) F‖ := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  let p := enlargedFamily d e F W
  let w := insertionWarmWeights d e F
  let z := insertionProjectedWeights d e F W
  have h := exponential_separated hc q n
  have hQ := exponential_prefixSq_pos hc hq
  have hs := exponential_scale_pos hc hq n F
  have huniq : ∀ z', AffineProjectionOn p Finset.univ z' → z' = z := fun z' hz =>
    insertion_projection_unique d h.window_ne F W hQ.ne' (by linarith) hs hz
  have hpoint : weightedPoint p Finset.univ z = enlargedPoint d e F W := Residual.weights_combination _ _ _
  have hnorm : ‖weightedPoint p Finset.univ z‖ < ‖point d e F‖ := by
    rw [hpoint]
    exact exponential_projection_norm_lt hc hq n F W hW
  cases run with
  | accept hz _ =>
    have he := huniq _ hz
    rw [he]
    exact hnorm
  | @delete A w' z' θ D B u m hz hbad hθ hD hnext =>
    have he := huniq _ hz
    subst z'
    have hθpos : 0 < θ := by
      by_cases hzero : W = ∅
      · subst W
        obtain ⟨i, _, hi⟩ := hbad
        have hp := h.insertion_empty_weights_pos F hQ (exponential_prefixRatio_lt_one hc hq) i
        exact (not_le_of_gt hp hi).elim
      · have hne := Finset.nonempty_iff_ne_empty.mpr hzero
        let ν := W.max' hne
        have hr := exponential_insertion_step hc hq n F W ν hW (Finset.max'_mem W hne)
          (fun j hj => Finset.le_max' W j hj)
        have ht := hθ.unique hr.2.2.1 (fun _ _ => rfl)
        rw [ht]
        exact hr.1
    have hw : ∑ i, w i = 1 := insertion_warm_sum d e F
    have hsum : ∑ i ∈ Finset.univ \ D, mixWeights w z θ i = 1 := by
      rw [hD.sum_sdiff, mixWeights_sum, hw, hz.1]
      ring
    have hnextnorm := hnext.affine_norm_le hsum
    rw [hD.weightedPoint_sdiff p] at hnextnorm
    have hmix := residual_mix_norm_le p 0 Finset.univ w z ⟨hθ.1, hθ.2.1⟩
    have hwpoint : weightedPoint p Finset.univ w = point d e F := insertion_warm_combination d e F W
    simp only [sub_zero, hwpoint] at hmix
    have hmul := mul_lt_mul_of_pos_left hnorm hθpos
    nlinarith only [hnextnorm, hmix, hmul]

theorem window_major_norm_lt {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hstate : IsWindowState c k C y) (run : WolfeMajorCycle o C y C' y' m) : ‖y'‖ < ‖y‖ := by
  obtain ⟨q, n, hk, F, rfl, rfl⟩ := hstate
  obtain ⟨D, z, hrun, _, hz⟩ := fixed_major_pullback q n k hk o _ _ run
  have hq : 0 < q := by
    by_contra hn
    have hzero : q = 0 := by omega
    have hstop := (fixed_window_stopping_iff hc q n k hk F ho).mpr hzero
    exact (not_le_of_gt run.1) hstop
  have hol := fixed_oracle_linopt c q n k hk o ho
  obtain ⟨W, henter, hW, _, _⟩ := exponential_oracle_support hc hq n F hol
  obtain ⟨B, u, hminor, _, hy⟩ :=
    (exponential_major_iff_minor hc hq n F W hW _ henter D z m).mp hrun
  rw [hz, (fixedCoordinates q n k hk).norm_map, (fixedCoordinates q n k hk).norm_map, ← hy]
  exact exponential_minor_norm_lt hc hq n F W hW hminor

end
end SPLP.Window

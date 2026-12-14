/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MinorStage
import SPLP.WolfeRun

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

theorem MinorCorrection.output_subset {p : κ → E} {A B : Finset κ} {w u : κ → ℝ} {n : ℕ}
    (h : MinorCorrection p A w B u n) : B ⊆ A := by
  induction h with
  | accept _ _ => exact Finset.Subset.refl _
  | delete _ _ _ _ _ ih => exact ih.trans Finset.sdiff_subset

omit [DecidableEq κ] in
theorem WolfeRun.affine_minimum {oracle : E → E} {start : E} {N : ℕ}
    (run : WolfeRun oracle start N) {m : ℕ} (hm : m ≤ N) :
    ∀ v ∈ affineSpan ℝ (run.corral m), ‖run.point m‖ ≤ ‖v‖ := by
  cases m with
  | zero =>
    rw [run.initial, run.initial_corral]
    intro v hv
    have hv' : v = start := by simpa using hv
    rw [hv']
  | succ m =>
    obtain ⟨_, κ, hκ, hdec, p, w, B, u, _, _, _, _, _, _, _, hrun, hB, hu⟩ := run.step m (by omega)
    rw [← hB, ← hu]
    exact hrun.output_projection.1.2

open Encoding

theorem WolfeRun.integer_vertices {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H : ℕ}
    (run : WolfeRun oracle start N) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) {m : ℕ} (hm : m ≤ N) :
    ∀ x ∈ run.corral m, IntegerVectorBound x H := by
  induction m with
  | zero => simpa only [run.initial_corral, Set.mem_singleton_iff, forall_eq] using hstart
  | succ m ih =>
    obtain ⟨_, κ, hκ, hdec, p, w, B, u, hrange, _, _, _, _, _, _, hrun, hB, _⟩ := run.step m (by omega)
    intro x hx
    rw [← hB] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact horacle _
    · exact ih (by omega) _ hi

/-- The actual warm weights in every valid major-cycle witness have the
fresh projection bound. This statement quantifies over all vertex labels
and all coefficient witnesses, rather than selecting a canonical run. -/
theorem WolfeRun.warm_encoding {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H : ℕ}
    (run : WolfeRun oracle start N) (hH : 1 ≤ H) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) {m : ℕ} (hm : m < N)
    (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ)
    (hrange : Set.range p = insert (oracle (run.point m)) (run.corral m))
    (hp : AffineIndependent ℝ p) (hs : ∑ i, w i = 1)
    (hw : weightedPoint p Finset.univ w = run.point m)
    (hz : ∀ i, p i = oracle (run.point m) → w i = 0) :
    CommonFractionBound w (projectionBound (Fintype.card ι) H) := by
  have hint : ∀ i, IntegerVectorBound (p i) H := by
    intro i
    have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact horacle _
    · exact run.integer_vertices hstart horacle hm.le _ hi
  apply Encoding.warm_encoding hH hint hp hs hw _ (run.affine_minimum hm.le)
  intro i hwi
  have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
  rcases hi with hi | hi
  · exact (hwi (hz i hi)).elim
  · exact hi

end
end SPLP

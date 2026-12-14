/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StageEncoding

namespace SPLP
noncomputable section
open Encoding

theorem Encoding.IntegerVectorBound.common {ι : Type} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {H : ℕ} (hx : IntegerVectorBound x H) (hH : 1 ≤ H) :
    CommonFractionBound (fun i => x i) H := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, 1, by decide, hH, fun i => ⟨(ha i).1, by simpa using (ha i).2.symm⟩⟩

/-- All completed points, including initialization and termination, have a
fresh height bound. The number of preceding major cycles is irrelevant. -/
theorem WolfeRun.completed_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H : ℕ}
    (run : WolfeRun oracle start N) (hH : 1 ≤ H) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) {m : ℕ} (hm : m ≤ N) :
    CommonFractionBound (fun i => run.point m i) (projectionBound (Fintype.card ι) H) := by
  cases m with
  | zero =>
    rw [run.initial]
    apply (hstart.common hH).mono
    have hb : 1 ≤ minorBound (Fintype.card ι + 1) (Fintype.card ι + 1) H := by
      have hH0 : 0 < H := by omega
      unfold minorBound
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc
      H = 1 * H * 1 := by ring
      _ ≤ projectionBound (Fintype.card ι) H :=
        Nat.mul_le_mul (Nat.mul_le_mul_right H (by omega)) hb
  | succ m =>
    obtain ⟨_, κ, hκ, hdec, p, w, B, u, hrange, hp, _, _, _, _, _, hrun, _, hu⟩ := run.step m (by omega)
    have hint : ∀ i ∈ B, IntegerVectorBound (p i) H := by
      intro i _
      have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
      rcases hi with hi | hi
      · rw [hi]; exact horacle _
      · exact run.integer_vertices hstart horacle (by omega) _ hi
    rw [← hu]
    exact (projection_on_encoding hH hint (hp.subtype (↑B : Set κ)) hrun.output_projection.1).2

/-- Encoding for every finite realization of every correction loop in a
completed run. Its hypotheses are the actual algorithm's witness conditions;
neither a selected trajectory nor selected barycentric formulas are used. -/
def RunStageEncoded {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N : ℕ}
    (run : WolfeRun oracle start N) (K : ℕ) : Prop :=
  (∀ m ≤ N, CommonFractionBound (fun i => run.point m i) K) ∧
  ∀ m < N, ∀ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ),
    Set.range p = insert (oracle (run.point m)) (run.corral m) →
    AffineIndependent ℝ p → (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    weightedPoint p Finset.univ w = run.point m →
    (∀ i, p i = oracle (run.point m) → w i = 0) →
    ∀ B u C v, MinorStage p Finset.univ w B u (run.minorCount m) C v → StageEncoded p C v K

theorem WolfeRun.stages_encoded {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) (hshort : ∀ m < N, run.minorCount m ≤ 2) :
    RunStageEncoded run (stageHeight c (Fintype.card ι)) := by
  have hnum := short_stage_heights hc hd hHc
  refine ⟨fun m hm => (run.completed_encoding hH hstart horacle hm).mono (hnum.1.trans hnum.2.1), ?_⟩
  intro m hm κ hκ hdec p w hrange hp hw0 hs hw hz B u C v hvisit
  have hint : ∀ i ∈ (Finset.univ : Finset κ), IntegerVectorBound (p i) H := by
    intro i _
    have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact horacle _
    · exact run.integer_vertices hstart horacle hm.le _ hi
  have hwe := run.warm_encoding hH hstart horacle hm p w hrange hp hs hw hz
  exact minor_stage_encoding hc hd hH hHc hint hp (hwe.comp Subtype.val)
    (fun i _ => hw0 i) (hshort m hm) hvisit

end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMetricRun

namespace SPLP.Star
noncomputable section
open Counter

def gramCycleVertices (c : ℝ) (b m : ℕ) : CycleIndex b m → GramCoordinates (Fin (b + 1)) :=
  toGram ∘ enlargedVertices c b m

theorem gramCycle_embedding (c : ℝ) (b m : ℕ) :
    gramEmbedding ∘ gramCycleVertices c b m = cycleVertices c b m := by
  funext i
  exact gramEmbedding_toGram _

theorem gramCycle_projection_iff (c : ℝ) (b m : ℕ) (A : Finset (CycleIndex b m))
    (z : CycleIndex b m → ℝ) :
    AffineProjectionOn (gramCycleVertices c b m) A z ↔
      AffineProjectionOn (cycleVertices c b m) A z := by
  have h := (Forest.GramSpace.transfer (Forest.star (Fin (b + 1))) (Forest.star_acyclic _)).projection_iff
    (gramCycleVertices c b m) A z
  change AffineProjectionOn (gramEmbedding ∘ gramCycleVertices c b m) A z ↔ _ at h
  rw [gramCycle_embedding] at h
  exact h.symm

theorem gramCycle_path_iff (c : ℝ) (b m : ℕ) (A B : Finset (CycleIndex b m))
    (w u : CycleIndex b m → ℝ) (path : List (Finset (CycleIndex b m))) :
    CorrectionPath (AffineProjectionOn (gramCycleVertices c b m)) A w B u path ↔
      CorrectionPath (AffineProjectionOn (cycleVertices c b m)) A w B u path := by
  have h := (Forest.GramSpace.transfer (Forest.star (Fin (b + 1))) (Forest.star_acyclic _)).correctionPath_iff
    (gramCycleVertices c b m) A B w u path
  change CorrectionPath (AffineProjectionOn (gramEmbedding ∘ gramCycleVertices c b m)) A w B u path ↔ _ at h
  rw [gramCycle_embedding] at h
  exact h.symm

/-- The internal assertions of run transfer, with actual projections and
full correction paths in the two metrics. Ratio values are not equated. -/
def CycleTransfer (c : ℝ) (b m : ℕ) : Prop :=
  (∀ z₀ z₁ : CycleIndex b m → ℝ,
    AffineProjectionOn (enlargedVertices c b m) Finset.univ z₀ →
    AffineProjectionOn (gramCycleVertices c b m) Finset.univ z₁ →
    (∀ i, z₁ i ≤ 0 ↔ z₀ i ≤ 0) ∧
    ratioMinimizers (cycleWarm c b m) z₁ = ratioMinimizers (warmWeights c b m) z₀ ∧
    (∀ i j, z₀ i ≤ 0 → z₀ j ≤ 0 →
      (wolfeRatio (cycleWarm c b m) z₁ i ≤ wolfeRatio (cycleWarm c b m) z₁ j ↔
        wolfeRatio (warmWeights c b m) z₀ i ≤ wolfeRatio (warmWeights c b m) z₀ j) ∧
      (wolfeRatio (cycleWarm c b m) z₁ i = wolfeRatio (cycleWarm c b m) z₁ j ↔
        wolfeRatio (warmWeights c b m) z₀ i = wolfeRatio (warmWeights c b m) z₀ j))) ∧
  (∀ (B₀ B₁ : Finset (CycleIndex b m)) (u₀ u₁ : CycleIndex b m → ℝ)
      (path₀ path₁ : List (Finset (CycleIndex b m))),
    CorrectionPath (AffineProjectionOn (enlargedVertices c b m))
      Finset.univ (warmWeights c b m) B₀ u₀ path₀ →
    CorrectionPath (AffineProjectionOn (gramCycleVertices c b m))
      Finset.univ (cycleWarm c b m) B₁ u₁ path₁ →
    B₁ = B₀ ∧ path₁ = path₀)

theorem cycle_transfer {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) : CycleTransfer c b m := by
  constructor
  · intro z₀ z₁ hz₀ hz₁
    exact projected_ratio_transfer hc hm hz₀ ((gramCycle_projection_iff c b m _ _).mp hz₁)
  · intro B₀ B₁ u₀ u₁ path₀ path₁ h₀ h₁
    exact correction_paths_agree hc hm h₀ ((gramCycle_path_iff c b m _ _ _ _ _).mp h₁)

theorem gram_correction_deletions_agree {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {D₀ D₁ B₀ B₁ : Finset (CycleIndex b m)}
    {z₀ z₁ u₀ u₁ : CycleIndex b m → ℝ} {θ₀ θ₁ : ℝ}
    {path₀ path₁ : List (Finset (CycleIndex b m))}
    (hz₀ : AffineProjectionOn (enlargedVertices c b m) Finset.univ z₀)
    (hz₁ : AffineProjectionOn (gramCycleVertices c b m) Finset.univ z₁)
    (hb₀ : ∃ i ∈ Finset.univ, z₀ i ≤ 0) (hb₁ : ∃ i ∈ Finset.univ, z₁ i ≤ 0)
    (hs₀ : MaximalFeasibleStep Finset.univ (warmWeights c b m) z₀ θ₀)
    (hs₁ : MaximalFeasibleStep Finset.univ (cycleWarm c b m) z₁ θ₁)
    (hd₀ : AllowedDeletion Finset.univ (mixWeights (warmWeights c b m) z₀ θ₀) D₀)
    (hd₁ : AllowedDeletion Finset.univ (mixWeights (cycleWarm c b m) z₁ θ₁) D₁)
    (hn₀ : CorrectionPath (AffineProjectionOn (enlargedVertices c b m))
      (Finset.univ \ D₀) (mixWeights (warmWeights c b m) z₀ θ₀) B₀ u₀ path₀)
    (hn₁ : CorrectionPath (AffineProjectionOn (gramCycleVertices c b m))
      (Finset.univ \ D₁) (mixWeights (cycleWarm c b m) z₁ θ₁) B₁ u₁ path₁) : D₀ = D₁ :=
  correction_deletions_agree hc hm hz₀ ((gramCycle_projection_iff c b m _ _).mp hz₁)
    hb₀ hb₁ hs₀ hs₁ hd₀ hd₁ hn₀ ((gramCycle_path_iff c b m _ _ _ _ _).mp hn₁)

/-- The complete run-transfer corollary, strengthened by deriving
its margin premise for every printed parameter. Here `r=b+1`. The target is
the actual coefficient box with `I+J` inner product, not a Euclidean box.
Complete support paths and actual ratio ties are part of the conclusion. -/
theorem run_transfer {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (∀ m < 2 ^ b, ‖closedPoint c b m‖ ^ 2 < (b + 2 : ℝ) * activeWeights c b m none) ∧
    ‖closedPoint c b (2 ^ b)‖ ^ 2 < (b + 2 : ℝ) * terminalWeights c b none ∧
    (∀ m < 2 ^ b, ‖projectedPoint c b m‖ ^ 2 < (b + 2 : ℝ) * projectedWeights c b m (some none)) ∧
    Nonempty (WolfeRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b)) ∧
    Nonempty (WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) (2 ^ b)) ∧
    (∀ z : GramCoordinates (Fin (b + 1)), gramOracle c b z ∈ toGram '' box c b ∧
      ∀ x ∈ toGram '' box c b, inner ℝ (gramOracle c b z) z ≤ inner ℝ x z) ∧
    (∀ N M (boxrun : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) N)
        (starrun : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) M),
      N = 2 ^ b ∧ M = 2 ^ b ∧
      (∀ m ≤ 2 ^ b, starrun.corral m = toGram '' boxrun.corral m ∧
        starrun.point m = toGram (transformedPoint (boxrun.point m))) ∧
      (∀ m < 2 ^ b, starrun.minorCount m = boxrun.minorCount m ∧
        gramOracle c b (starrun.point m) = toGram (boxOracle c b (boxrun.point m)))) ∧
    (∀ m < 2 ^ b, CycleTransfer c b m) := by
  exact ⟨fun _ hm => (corral_margin hc hm).2, terminal_margin hc b,
    fun _ hm => (enlarged_margin hc hm).2, ⟨Counter.explicitWolfeRun hc b⟩,
    gram_wolfe_exists hc b, gramOracle_minimizes (by linarith) b,
    fun _ _ boxrun starrun => gram_wolfe_matches_box hc boxrun starrun,
    fun _ hm => cycle_transfer hc hm⟩

end
end SPLP.Star

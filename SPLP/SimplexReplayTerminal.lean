/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayTrace

namespace SPLP.Simplex
noncomputable section

/-- The real stopping test is preserved in both directions, for arbitrary
stored weights agreeing on the active supports with the corresponding
normalized states. -/
theorem replay_terminal_iff (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (ha : ∀ i∈A,0≤a i)
    (W : Coord k → ℝ) (hW : ∀ i∈A,W i=canonicalNNLSWeights (vertices k) (nnlsWeight k) A a i)
    (V : Coord (k+1) → ℝ) (hV : ∀ i∈replayFullSupport k A,V i=replayFullWarm k A a i) :
    (∀ i,0≤nnlsGradient (nnlsColumns k) Lift.target A W i) ↔
      ∀ i,0≤nnlsGradient (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) V i := by
  have hp : weightedPoint (nnlsColumns k) A W=
      weightedPoint (nnlsColumns k) A (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) :=
    Finset.sum_congr rfl (fun i hi => by rw [hW i hi])
  have hp' : weightedPoint (nnlsColumns (k+1)) (replayFullSupport k A) V=
      weightedPoint (nnlsColumns (k+1)) (replayFullSupport k A) (replayFullWarm k A a) :=
    Finset.sum_congr rfl (fun i hi => by rw [hV i hi])
  have hg (i : Coord k) : nnlsGradient (nnlsColumns k) Lift.target A W i=
      nnlsPrice k (weightedPoint (vertices k) A a) i := by
    rw [nnlsGradient,hp,← nnlsGradient,canonical_old_gradient k A a hs]
  have hg' (i : Coord (k+1)) : nnlsGradient (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) V i=
      nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A a)) i := by
    rw [nnlsGradient,hp',← nnlsGradient,replayFullWarm_gradient k A a hs]
  simp only [hg,hg']
  have hf := replayPriceFactor_pos k (affine_weights_norm_pos k A a hs)
  constructor
  · intro h i
    rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | rfl | rfl
    · rw [replay_nnlsPrice_old]
      exact mul_nonneg hf.le (h j)
    · exact nnlsPrice_nonneg _ _ _ (replay_p_excess_pos k A a hs ha).le
    · exact nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ false).ge
    · exact nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ true).ge
  · intro h i
    have hh := h (padIndex k i)
    rw [replay_nnlsPrice_old] at hh
    nlinarith

end
end SPLP.Simplex

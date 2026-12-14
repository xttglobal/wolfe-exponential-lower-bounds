/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionEncoding

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- A stage visited by some legal execution with the specified endpoints
and projection count. Quantification over this relation includes every
allowed projection, ratio choice and deletion convention. -/
inductive MinorStage (p : κ → E) :
    Finset κ → (κ → ℝ) → Finset κ → (κ → ℝ) → ℕ → Finset κ → (κ → ℝ) → Prop
  | first {A w B u n} (run : MinorCorrection p A w B u n) : MinorStage p A w B u n A w
  | after {A w z θ D B u n C v} (projection : AffineProjectionOn p A z)
      (nonpositive : ∃ i ∈ A, z i ≤ 0) (step : MaximalFeasibleStep A w z θ)
      (deletion : AllowedDeletion A (mixWeights w z θ) D)
      (next : MinorCorrection p (A \ D) (mixWeights w z θ) B u n)
      (visit : MinorStage p (A \ D) (mixWeights w z θ) B u n C v) :
      MinorStage p A w B u (n + 1) C v

theorem MinorStage.run {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) : MinorCorrection p A w B u n := by
  cases h with
  | first h => exact h
  | after hz hbad hθ hD hn _ => exact .delete hz hbad hθ hD hn

theorem MinorStage.continuation {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) : ∃ m, MinorCorrection p C v B u m := by
  induction h with
  | first h => exact ⟨_, h⟩
  | after _ _ _ _ _ _ ih => exact ih

theorem MinorStage.subset {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) : C ⊆ A := by
  induction h with
  | first _ => exact Finset.Subset.refl _
  | after _ _ _ _ _ _ ih => exact ih.trans Finset.sdiff_subset

theorem MinorStage.nonempty {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) : C.Nonempty := by
  obtain ⟨m, hm⟩ := h.continuation
  have hh := hm.projection_count
  exact Finset.card_pos.mp (by omega)

theorem MinorStage.one {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ}
    (h : MinorStage p A w B u 1 C v) : C = A ∧ v = w := by
  cases h with
  | first _ => exact ⟨rfl, rfl⟩
  | after _ _ _ _ hn _ => have hh := hn.projection_count; omega

theorem MinorStage.nonneg {p : κ → E} {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) (hw : ∀ i ∈ A, 0 ≤ w i) : ∀ i ∈ C, 0 ≤ v i := by
  induction h with
  | first _ => exact hw
  | after _ _ hθ _ _ _ ih => exact ih (fun i hi => hθ.2.2.1 i (Finset.mem_sdiff.mp hi).1)

namespace Encoding

/-- The single-deletion property prevents the height bound from being
iterated over the exponentially many major cycles. This bounds every
visited stage, not just the output of correction. -/
theorem minor_stage_warm_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A B C : Finset κ} {w u v : κ → ℝ} {n H : ℕ}
    (hH : 1 ≤ H) (hint : ∀ i ∈ A, IntegerVectorBound (p i) H) (hp : AffineIndependent ℝ p)
    (hw : CommonFractionBoundOn A w (projectionBound (Fintype.card ι) H))
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hn : n ≤ 2) (h : MinorStage p A w B u n C v) :
    CommonFractionBoundOn C v (6 * projectionBound (Fintype.card ι) H ^ 4) := by
  have hR := projectionBound_pos (d := Fintype.card ι) hH
  cases h with
  | first _ =>
    exact CommonFractionBound.mono hw (by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) (projectionBound (Fintype.card ι) H)])
  | @after A w z θ D B u n C v hz _ hθ _ hnext hvisit =>
    have hc := hnext.projection_count
    have hn1 : n = 1 := by omega
    subst n
    obtain ⟨rfl, rfl⟩ := hvisit.one
    have hze := (projection_on_encoding hH hint (hp.subtype (↑A : Set κ)) hz).1
    have hm := (maximal_step_encoding hR hw hze hw0 hθ).2
    exact hm.mono_set Finset.sdiff_subset

end Encoding
end
end SPLP

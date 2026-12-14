/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.HomogeneousCorrectionEncoding
import SPLP.StageEncoding

namespace SPLP.Encoding
noncomputable section

/-- A uniform height allowing every legal deletion in an affine correction.
Its logarithm is polynomial in dimension and input bit length. -/
def generalStageHeight (d H : ℕ) : ℕ :=
  (d+1)*H*(2*projectionBound d H)^ (d+2)*projectionBound d H

theorem minor_stage_general_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A B C : Finset κ} {w u v : κ → ℝ} {n H : ℕ}
    (hH : 1 ≤ H) (hint : ∀ i ∈ A, IntegerVectorBound (p i) H) (hp : AffineIndependent ℝ p)
    (hw : CommonFractionBoundOn A w (projectionBound (Fintype.card ι) H))
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (h : MinorStage p A w B u n C v) :
    StageEncoded p C v (generalStageHeight (Fintype.card ι) H) := by
  let d := Fintype.card ι
  let R := projectionBound d H
  let W := (2*R)^(d+1)*R
  let T := 2*W*R
  let K := (d+1)*H*T
  have hR : 1 ≤ R := projectionBound_pos hH
  have hRW : R ≤ W := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hWT : W ≤ T := by dsimp [T]; nlinarith
  have hTK : T ≤ K := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hWK := hWT.trans hTK
  have hRK := hRW.trans hWK
  have hcard (D : Finset κ) : D.card ≤ d+1 := by
    have hh := (Lift.columns_independent _ (hp.subtype (↑D : Set κ))).fintype_card_le_finrank
    rw [finrank_euclideanSpace,Fintype.card_option] at hh
    change Fintype.card D ≤ d+1 at hh
    simpa only [Fintype.card_coe] using hh
  have hv := minor_stage_homogeneous_warm hR hR
    (fun D hD z hz => (projection_on_encoding hH (fun i hi => hint i (hD hi))
      (hp.subtype (↑D : Set κ)) hz).1) hw hw0 h
  have hvW : CommonFractionBoundOn C v W := hv.mono
    (Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) (hcard A)))
  have hintC : ∀ i ∈ C, IntegerVectorBound (p i) H := fun i hi => hint i (h.subset hi)
  have hpoint {f : κ → ℝ} {L : ℕ} (hf : CommonFractionBoundOn C f L) (hL : L ≤ T) :
      CommonFractionBound (fun i => weightedPoint p C f i) K :=
    (weightedPoint_encoding h.nonempty hH hintC hf).mono
      (Nat.mul_le_mul (Nat.mul_le_mul_right H (hcard C)) hL)
  have henc : StageEncoded p C v K := by
    refine ⟨hvW.mono hWK,hpoint hvW hWT,?_⟩
    intro z hz
    have he := projection_on_encoding hH hintC (hp.subtype (↑C : Set κ)) hz
    refine ⟨he.1.mono hRK,he.2.mono hRK,?_,?_⟩
    · intro i hi hneq
      exact (hvW.ratio_and_mix he.1 ⟨i,hi⟩ hneq).1.mono hTK
    · intro θ hθ
      have hm := maximal_step_homogeneous_encoding (hR.trans hRW) hR hvW he.1 (h.nonneg hw0) hθ
      exact ⟨hm.1.mono hTK,hm.2.mono hTK,hpoint hm.2 le_rfl⟩
  convert henc using 1
  dsimp [K,T,W,generalStageHeight]
  rw [show d+2=(d+1)+1 from rfl,pow_succ]
  ring

/-- This height is a cubic-exponent bound, independent of the number of
major cycles. The enlarged base allows reuse of the existing scalar API. -/
theorem generalStageHeight_le_stageHeight {c d H : ℕ}
    (hc : 2 ≤ c) (hd : 1 ≤ d) (hHc : H ≤ c^d) :
    generalStageHeight d H ≤ stageHeight (c^(d+1)) d := by
  have hc1 : 1 ≤ c := by omega
  have hd2 : 1 ≤ d^2 := by nlinarith
  have hR : projectionBound d H ≤ c^(10*d^2) := projectionBound_le_pow hc hd hHc
  have hdim : d+1 ≤ c^d :=
    (show d+1 ≤ 2^d by have h := Nat.lt_two_pow_self (n := d); omega).trans (Nat.pow_le_pow_left hc d)
  have h2 : 2 ≤ c^(d^2) := hc.trans (by simpa using Nat.pow_le_pow_right hc1 hd2)
  have h2R : 2*projectionBound d H ≤ c^(11*d^2) := by
    calc
      _ ≤ c^(d^2)*c^(10*d^2) := Nat.mul_le_mul h2 hR
      _ = _ := by rw [← pow_add]; congr 1; ring
  calc
    _ ≤ (c^d*c^d)*(c^(11*d^2))^(d+2)*c^(10*d^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdim hHc) (Nat.pow_le_pow_left h2R _)) hR
    _ = c^(2*d+11*d^2*(d+2)+10*d^2) := by rw [← pow_mul,← pow_add,← pow_add,← pow_add]; congr 1; ring
    _ ≤ c^((d+1)*(180*d^2)) := Nat.pow_le_pow_right hc1 (by nlinarith)
    _ = _ := by simp only [stageHeight,pow_mul]

theorem StageEncoded.mono {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {H K : ℕ}
    (h : StageEncoded p A w H) (hHK : H ≤ K) : StageEncoded p A w K := by
  refine ⟨h.1.mono hHK,h.2.1.mono hHK,?_⟩
  intro z hz
  have he := h.2.2 z hz
  refine ⟨he.1.mono hHK,he.2.1.mono hHK,fun i hi hne => (he.2.2.1 i hi hne).mono hHK,?_⟩
  intro θ hθ
  have hm := he.2.2.2 θ hθ
  exact ⟨hm.1.mono hHK,hm.2.1.mono hHK,hm.2.2.mono hHK⟩

end
end SPLP.Encoding

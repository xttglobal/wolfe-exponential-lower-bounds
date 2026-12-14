/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeEncoding

namespace SPLP.Encoding
noncomputable section

def stageHeight (c d : ℕ) := c ^ (180 * d ^ 2)

/-- A deliberately uniform constant bounds every projection, one correction,
and a further ratio test at every visited stage. No bound depends on time. -/
theorem short_stage_heights {c d H : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) (hH : H ≤ c ^ d) :
    let R := projectionBound d H
    let W := 6 * R ^ 4
    R ≤ W ∧ W ≤ stageHeight c d ∧
    (d + 1) * H * W ≤ stageHeight c d ∧
    2 * W ^ 2 ≤ stageHeight c d ∧
    6 * W ^ 4 ≤ stageHeight c d ∧
    (d + 1) * H * (6 * W ^ 4) ≤ stageHeight c d := by
  dsimp only
  let R := projectionBound d H
  let W := 6 * R ^ 4
  have hc1 : 1 ≤ c := by omega
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hR : R ≤ c ^ (10 * d ^ 2) := projectionBound_le_pow hc hd hH
  have hdim : d + 1 ≤ c ^ d :=
    (show d + 1 ≤ 2 ^ d by have hh := Nat.lt_two_pow_self (n := d); omega).trans (Nat.pow_le_pow_left hc d)
  have h6 : 6 ≤ c ^ (3 * d ^ 2) := by
    calc
      _ ≤ c ^ 3 := by nlinarith [Nat.pow_le_pow_left hc 3]
      _ ≤ _ := pow_le_pow_right₀ hc1 (by omega)
  have h2 : 2 ≤ c ^ (d ^ 2) := hc.trans (by simpa using pow_le_pow_right₀ hc1 hd2)
  have hW : W ≤ c ^ (43 * d ^ 2) := by
    calc
      _ ≤ c ^ (3 * d ^ 2) * (c ^ (10 * d ^ 2)) ^ 4 := Nat.mul_le_mul h6 (Nat.pow_le_pow_left hR 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hM : 6 * W ^ 4 ≤ c ^ (175 * d ^ 2) := by
    calc
      _ ≤ c ^ (3 * d ^ 2) * (c ^ (43 * d ^ 2)) ^ 4 := Nat.mul_le_mul h6 (Nat.pow_le_pow_left hW 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hfactor : (d + 1) * H ≤ c ^ (2 * d ^ 2) := by
    calc
      _ ≤ c ^ d * c ^ d := Nat.mul_le_mul hdim hH
      _ = c ^ (2 * d) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hc1 (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := Nat.le_self_pow (by decide : 4 ≠ 0) R
    change R ≤ 6 * R ^ 4
    omega
  · exact hW.trans (pow_le_pow_right₀ hc1 (by omega))
  · calc
      _ ≤ c ^ (2 * d ^ 2) * c ^ (43 * d ^ 2) := Nat.mul_le_mul hfactor hW
      _ = c ^ (45 * d ^ 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hc1 (by omega)
  · calc
      _ ≤ c ^ (d ^ 2) * (c ^ (43 * d ^ 2)) ^ 2 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left hW 2)
      _ = c ^ (87 * d ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hc1 (by omega)
  · exact hM.trans (pow_le_pow_right₀ hc1 (by omega))
  · calc
      _ ≤ c ^ (2 * d ^ 2) * c ^ (175 * d ^ 2) := Nat.mul_le_mul hfactor hM
      _ = c ^ (177 * d ^ 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hc1 (by omega)

/-- The norm method's scalar data at one stage. Inactive coefficients are
excluded, since the algorithm does not use or constrain their values. -/
def StageEncoded {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ) (K : ℕ) : Prop :=
  CommonFractionBoundOn A w K ∧
  CommonFractionBound (fun i => weightedPoint p A w i) K ∧
  (∀ z, AffineProjectionOn p A z →
    CommonFractionBoundOn A z K ∧
    CommonFractionBound (fun i => weightedPoint p A z i) K ∧
    (∀ i ∈ A, w i - z i ≠ 0 → FractionBound (w i / (w i - z i)) K) ∧
    (∀ θ, MaximalFeasibleStep A w z θ →
      FractionBound θ K ∧ CommonFractionBoundOn A (mixWeights w z θ) K ∧
      CommonFractionBound (fun i => weightedPoint p A (mixWeights w z θ) i) K))

theorem minor_stage_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A B C : Finset κ} {w u v : κ → ℝ} {n H c : ℕ}
    (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι) (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι)
    (hint : ∀ i ∈ A, IntegerVectorBound (p i) H) (hp : AffineIndependent ℝ p)
    (hw : CommonFractionBoundOn A w (projectionBound (Fintype.card ι) H))
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hn : n ≤ 2) (h : MinorStage p A w B u n C v) :
    StageEncoded p C v (stageHeight c (Fintype.card ι)) := by
  let R := projectionBound (Fintype.card ι) H
  let W := 6 * R ^ 4
  have hnum := short_stage_heights hc hd hHc
  have hv : CommonFractionBoundOn C v W := minor_stage_warm_encoding hH hint hp hw hw0 hn h
  have hintC : ∀ i ∈ C, IntegerVectorBound (p i) H := fun i hi => hint i (h.subset hi)
  have hcard : C.card ≤ Fintype.card ι + 1 := by
    have hh := (Lift.columns_independent _ (hp.subtype (↑C : Set κ))).fintype_card_le_finrank
    rw [finrank_euclideanSpace, Fintype.card_option] at hh
    change Fintype.card C ≤ Fintype.card ι + 1 at hh
    simpa only [Fintype.card_coe] using hh
  have hwp := weightedPoint_encoding h.nonempty hH hintC hv
  refine ⟨CommonFractionBound.mono hv hnum.2.1, hwp.mono ?_, ?_⟩
  · exact (Nat.mul_le_mul_right W (Nat.mul_le_mul_right H hcard)).trans hnum.2.2.1
  · intro z hz
    have hze := projection_on_encoding hH hintC (hp.subtype (↑C : Set κ)) hz
    have hzW : CommonFractionBoundOn C z W := CommonFractionBound.mono hze.1 hnum.1
    refine ⟨CommonFractionBound.mono hzW hnum.2.1, hze.2.mono (hnum.1.trans hnum.2.1), ?_, ?_⟩
    · intro i hi hneq
      exact ((hv.coordinate hi).ratio (hzW.coordinate hi) hneq).mono hnum.2.2.2.1
    · intro θ hθ
      have hW : 1 ≤ W := (projectionBound_pos hH).trans hnum.1
      have he := maximal_step_encoding hW hv hzW (h.nonneg hw0) hθ
      refine ⟨he.1.mono hnum.2.2.2.1, CommonFractionBound.mono he.2 hnum.2.2.2.2.1, ?_⟩
      exact (weightedPoint_encoding h.nonempty hH hintC he.2).mono
        ((Nat.mul_le_mul_right (6 * W ^ 4) (Nat.mul_le_mul_right H hcard)).trans hnum.2.2.2.2.2)

end
end SPLP.Encoding

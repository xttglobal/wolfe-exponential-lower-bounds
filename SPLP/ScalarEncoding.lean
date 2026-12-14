/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RunEncoding

namespace SPLP.Encoding
noncomputable section

theorem CommonFractionBound.inner {ι : Type} [Fintype ι] [Nonempty ι]
    {x y : EuclideanSpace ℝ ι} {H K : ℕ}
    (hx : CommonFractionBound (fun i => x i) H) (hy : CommonFractionBound (fun i => y i) K) :
    FractionBound (inner ℝ x y) (Fintype.card ι * H * K) := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hx.dotProduct hy

def scalarHeight (c d : ℕ) := c ^ (800 * d ^ 2)

theorem scalar_heights {c d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    stageHeight c d ≤ scalarHeight c d ∧
    d * stageHeight c d * stageHeight c d ≤ scalarHeight c d ∧
    2 * (d * stageHeight c d * stageHeight c d) ^ 2 ≤ scalarHeight c d := by
  have hc1 : 1 ≤ c := by omega
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hdim : d ≤ c ^ (d ^ 2) := by
    calc
      d ≤ 2 ^ d := Nat.lt_two_pow_self.le
      _ ≤ c ^ d := Nat.pow_le_pow_left hc d
      _ ≤ _ := pow_le_pow_right₀ hc1 (by nlinarith)
  have h2 : 2 ≤ c ^ (d ^ 2) := hc.trans (by simpa using pow_le_pow_right₀ hc1 hd2)
  have hdot : d * stageHeight c d * stageHeight c d ≤ c ^ (361 * d ^ 2) := by
    calc
      _ ≤ c ^ (d ^ 2) * stageHeight c d * stageHeight c d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdim)
      _ = _ := by unfold stageHeight; rw [← pow_add, ← pow_add]; congr 1; ring
  refine ⟨pow_le_pow_right₀ hc1 (by omega), hdot.trans (pow_le_pow_right₀ hc1 (by omega)), ?_⟩
  calc
    _ ≤ c ^ (d ^ 2) * (c ^ (361 * d ^ 2)) ^ 2 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left hdot 2)
    _ = c ^ (723 * d ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ hc1 (by omega)

inductive StagePoint {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ) : EuclideanSpace ℝ ι → Prop
  | warm : StagePoint p A w (weightedPoint p A w)
  | vertex (i : κ) (hi : i ∈ A) : StagePoint p A w (p i)
  | projection (z : κ → ℝ) (hz : AffineProjectionOn p A z) : StagePoint p A w (weightedPoint p A z)
  | mixed (z : κ → ℝ) (hz : AffineProjectionOn p A z) (θ : ℝ) (hθ : MaximalFeasibleStep A w z θ) :
      StagePoint p A w (weightedPoint p A (mixWeights w z θ))

/-- The rational quantities actually consulted by exact Wolfe correction:
maintained weights, affine weights, nonzero ratios, segment parameters,
corrected weights, point coordinates, inner products and residual tests. -/
inductive StageScalar {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ) : ℝ → Prop
  | warm (i : κ) (hi : i ∈ A) : StageScalar p A w (w i)
  | projection (z : κ → ℝ) (hz : AffineProjectionOn p A z) (i : κ) (hi : i ∈ A) : StageScalar p A w (z i)
  | ratio (z : κ → ℝ) (hz : AffineProjectionOn p A z) (i : κ) (hi : i ∈ A) (hne : w i - z i ≠ 0) :
      StageScalar p A w (w i / (w i - z i))
  | step (z : κ → ℝ) (hz : AffineProjectionOn p A z) (θ : ℝ) (hθ : MaximalFeasibleStep A w z θ) :
      StageScalar p A w θ
  | mixed (z : κ → ℝ) (hz : AffineProjectionOn p A z) (θ : ℝ) (hθ : MaximalFeasibleStep A w z θ)
      (i : κ) (hi : i ∈ A) : StageScalar p A w (mixWeights w z θ i)
  | coordinate {x} (hx : StagePoint p A w x) (i : ι) : StageScalar p A w (x i)
  | inner {x y} (hx : StagePoint p A w x) (hy : StagePoint p A w y) : StageScalar p A w (inner ℝ x y)
  | residual {x y} (hx : StagePoint p A w x) (hy : StagePoint p A w y) :
      StageScalar p A w (inner ℝ x y - ‖x‖ ^ 2)

theorem StageEncoded.point {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {K : ℕ}
    (h : StageEncoded p A w K) (hint : ∀ i ∈ A, CommonFractionBound (fun j => p i j) K)
    {x} (hx : StagePoint p A w x) : CommonFractionBound (fun i => x i) K := by
  cases hx with
  | warm => exact h.2.1
  | vertex i hi => exact hint i hi
  | projection z hz => exact (h.2.2 z hz).2.1
  | mixed z hz θ hθ => exact ((h.2.2 z hz).2.2.2 θ hθ).2.2

theorem StageEncoded.scalar {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {c : ℕ}
    (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι) (h : StageEncoded p A w (stageHeight c (Fintype.card ι)))
    (hint : ∀ i ∈ A, CommonFractionBound (fun j => p i j) (stageHeight c (Fintype.card ι)))
    {x : ℝ} (hx : StageScalar p A w x) : FractionBound x (scalarHeight c (Fintype.card ι)) := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hb := scalar_heights hc hd
  cases hx with
  | warm i hi => exact (h.1.coordinate hi).mono hb.1
  | projection z hz i hi => exact ((h.2.2 z hz).1.coordinate hi).mono hb.1
  | ratio z hz i hi hne => exact ((h.2.2 z hz).2.2.1 i hi hne).mono hb.1
  | step z hz θ hθ => exact (((h.2.2 z hz).2.2.2 _ hθ).1).mono hb.1
  | mixed z hz θ hθ i hi => exact ((((h.2.2 z hz).2.2.2 θ hθ).2.1).coordinate hi).mono hb.1
  | coordinate hx i => exact ((h.point hint hx).coordinate i).mono hb.1
  | inner hx hy => exact ((h.point hint hx).inner (h.point hint hy)).mono hb.2.1
  | residual hx hy =>
    rw [← real_inner_self_eq_norm_sq]
    have hx' := h.point hint hx
    have he := (hx'.inner (h.point hint hy)).sub (hx'.inner hx')
    apply he.mono
    simpa only [pow_two, Nat.mul_assoc] using hb.2.2

theorem StageEncoded.binary_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {c : ℕ}
    (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι) (h : StageEncoded p A w (stageHeight c (Fintype.card ι)))
    (hint : ∀ i ∈ A, CommonFractionBound (fun j => p i j) (stageHeight c (Fintype.card ι)))
    {x : ℝ} (hx : StageScalar p A w x) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 1600 * (c.log2 + 1) * Fintype.card ι ^ 2 + 3 := by
  have he : 2 * (c.log2 + 1) * (800 * Fintype.card ι ^ 2) + 3 =
      1600 * (c.log2 + 1) * Fintype.card ι ^ 2 + 3 := by ring
  simpa only [he] using (h.scalar hc hd hint hx).binary_encoding (le_refl (c ^ (800 * Fintype.card ι ^ 2)))

end
end SPLP.Encoding

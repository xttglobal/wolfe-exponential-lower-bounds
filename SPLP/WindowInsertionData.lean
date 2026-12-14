/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowSharpBounds

namespace SPLP.Window
noncomputable section
open scoped Classical
open Matrix
variable {π κ : Type} [Fintype π] [Fintype κ] [LinearOrder κ]

def gammaSum (F : Rows κ) (W : Finset κ) : ℝ := ∑ i ∈ W, F.gamma i
def indicator (W : Finset κ) (i : κ) : ℝ := if i ∈ W then 1 else 0
def enteringColumn (d : π → ℝ) (e : κ → ℝ) (W : Finset κ) : EuclideanSpace ℝ (π ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim d (fun r => if r ∈ W then e r else 0))
def enlargedColumns (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) :
    Option κ → EuclideanSpace ℝ (π ⊕ κ) := fun i => i.elim (enteringColumn d e W) (column d e F)
def enlargedFamily (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) :
    Option (Option κ) → EuclideanSpace ℝ (π ⊕ κ) := Residual.vertices anchor (enlargedColumns d e F W)

def prefixRatio (d : π → ℝ) : ℝ := prefixSum d / prefixSq d
def enteringWeight (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) : ℝ :=
  (prefixRatio d - momentOne e F) / (1 - gammaSum F W)
def oldProjectionWeights (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) : κ → ℝ :=
  F.solve (fun r => (e r)⁻¹ - enteringWeight d e F W * indicator W r)
def enlargedWeights (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) : Option κ → ℝ
  | none => enteringWeight d e F W
  | some j => oldProjectionWeights d e F W j
def enlargedPoint (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) : EuclideanSpace ℝ (π ⊕ κ) :=
  Residual.point anchor (enlargedColumns d e F W) (enlargedWeights d e F W)

theorem old_projection_decomposition (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) :
    oldProjectionWeights d e F W =
      F.solve (fun r => (e r)⁻¹) - enteringWeight d e F W • F.solve (indicator W) := by
  unfold oldProjectionWeights Rows.solve
  change F.matrixᵀ⁻¹ *ᵥ ((fun r => (e r)⁻¹) - enteringWeight d e F W • indicator W) = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem old_projection_column (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) (r : κ) :
    (∑ j, if r ∈ F.row j then oldProjectionWeights d e F W j else 0) =
      (e r)⁻¹ - enteringWeight d e F W * indicator W r := F.solve_column _ r

theorem old_projection_sum (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) :
    ∑ j, oldProjectionWeights d e F W j = momentOne e F - enteringWeight d e F W * gammaSum F W := by
  rw [oldProjectionWeights, F.solve_sum]
  simp [momentOne, gammaSum, indicator, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem enlarged_weights_sum (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ)
    (hW : gammaSum F W ≠ 1) : ∑ i, enlargedWeights d e F W i = prefixRatio d := by
  rw [Fintype.sum_option]
  simp only [enlargedWeights, old_projection_sum]
  have hn : 1 - gammaSum F W ≠ 0 := sub_ne_zero.mpr (Ne.symm hW)
  have ht : enteringWeight d e F W * (1 - gammaSum F W) = prefixRatio d - momentOne e F :=
    div_mul_cancel₀ _ hn
  nlinarith only [ht]

theorem enlarged_point_prefix (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ)
    (hW : gammaSum F W ≠ 1) (r : π) :
    enlargedPoint d e F W (Sum.inl r) = 1 - d r * prefixRatio d := by
  have hp (i : Option κ) : enlargedColumns d e F W i (Sum.inl r) = d r := by
    cases i <;> rfl
  change (Residual.point anchor (enlargedColumns d e F W) (enlargedWeights d e F W)) (Sum.inl r) = _
  simp only [Residual.point, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, hp,
    smul_eq_mul]
  change 1 - (∑ i, enlargedWeights d e F W i * d r) = _
  rw [← Finset.sum_mul, enlarged_weights_sum d e F W hW]
  ring

theorem enlarged_point_window (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) (r : κ) : enlargedPoint d e F W (Sum.inr r) = 0 := by
  have hs : (∑ j, oldProjectionWeights d e F W j * (if r ∈ F.row j then e r else 0)) =
      e r * ((e r)⁻¹ - enteringWeight d e F W * indicator W r) := by
    rw [← old_projection_column d e F W r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  change (Residual.point anchor (enlargedColumns d e F W) (enlargedWeights d e F W)) (Sum.inr r) = 0
  simp only [Residual.point, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Fintype.sum_option, enlargedColumns, enlargedWeights, Option.elim_none, Option.elim_some]
  change 1 - (enteringWeight d e F W * (if r ∈ W then e r else 0) +
    ∑ j, oldProjectionWeights d e F W j * (if r ∈ F.row j then e r else 0)) = 0
  rw [hs]
  unfold indicator
  split_ifs <;> field_simp [he r] <;> ring

end
end SPLP.Window

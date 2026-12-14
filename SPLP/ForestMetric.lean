/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestTheorem
import SPLP.WolfeAffineTransfer
import SPLP.CorrectionPath

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

/-- Generator coefficients equipped below with the actual forest Gram metric. -/
def GramSpace (F : OrientedGraph α ι) (_hF : F.graph.IsAcyclic) := ι → ℝ

namespace GramSpace
variable (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)

instance : AddCommGroup (GramSpace F hF) := inferInstanceAs (AddCommGroup (ι → ℝ))
instance : Module ℝ (GramSpace F hF) := inferInstanceAs (Module ℝ (ι → ℝ))

def psi : GramSpace F hF →ₗ[ℝ] EuclideanSpace ℝ α := embed F

theorem psi_injective : Function.Injective (psi F hF) := embed_injective F hF

instance : NormedAddCommGroup (GramSpace F hF) :=
  NormedAddCommGroup.induced _ _ (psi F hF) (psi_injective F hF)

instance : InnerProductSpace ℝ (GramSpace F hF) := InnerProductSpace.induced (psi F hF)

theorem inner_eq (a b : GramSpace F hF) :
    inner ℝ a b = inner ℝ (psi F hF a) (psi F hF b) := rfl

theorem norm_eq (a : GramSpace F hF) : ‖a‖ = ‖psi F hF a‖ := rfl

def transfer : AffineNormTransfer (GramSpace F hF) (EuclideanSpace ℝ α) where
  map := (psi F hF).toAffineMap
  scale := 1
  offset := 0
  scale_pos := zero_lt_one
  inner_eq a b := by simp only [one_mul, add_zero]; rfl

end GramSpace

def gram (F : OrientedGraph α ι) (i j : ι) : ℝ := inner ℝ (generator F i) (generator F j)

theorem inner_embed_eq_gram (F : OrientedGraph α ι) (a b : ι → ℝ) :
    inner ℝ (embed F a) (embed F b) = ∑ i, ∑ j, gram F i j * a i * b j := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, gram]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_positive_definite (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (a : ι → ℝ) (ha : a ≠ 0) : 0 < ∑ i, ∑ j, gram F i j * a i * a j := by
  rw [← inner_embed_eq_gram, real_inner_self_pos]
  intro hz
  exact ha (embed_injective F hF (by simpa using hz))

theorem generator_price (F : OrientedGraph α ι) (z : ι → ℝ) (j : ι) :
    inner ℝ (generator F j) (embed F z) = ∑ i, gram F j i * z i := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right, gram]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem GramSpace.inner_gram (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (a b : GramSpace F hF) :
    inner ℝ a b = ∑ i, ∑ j, gram F i j * (a : ι → ℝ) i * (b : ι → ℝ) j :=
  inner_embed_eq_gram F a b

end
end SPLP.Forest

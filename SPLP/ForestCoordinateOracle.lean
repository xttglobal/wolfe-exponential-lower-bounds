/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestMetric

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

namespace GramSpace
variable (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)

def box (A B : ι → ℝ) : Set (GramSpace F hF) := coordinateBox A B

theorem psi_bijOn (A B : ι → ℝ) :
    Set.BijOn (psi F hF) (box F hF A B) (basePolytope (setFunction F A B)) := by
  rw [basePolytope_eq_image F hF A B]
  exact ⟨fun s hs => ⟨s, hs, rfl⟩, (psi_injective F hF).injOn,
    fun _ ⟨s, hs, he⟩ => ⟨s, hs, he⟩⟩

theorem extremePoints_image (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j) :
    (basePolytope (setFunction F A B)).extremePoints ℝ =
      psi F hF '' (box F hF A B).extremePoints ℝ := by
  change _ = embed F '' (coordinateBox A B).extremePoints ℝ
  rw [coordinateBox_extremePoints A B hAB]
  exact basePolytope_extremePoints F hF A B hAB

def oracle (A B : ι → ℝ) (tie : α → ℕ) (z : GramSpace F hF) : GramSpace F hF :=
  fun j => if (∑ i, gram F j i * (z : ι → ℝ) i) < 0 ∨
      ((∑ i, gram F j i * (z : ι → ℝ) i) = 0 ∧ tie (F.tail j) < tie (F.head j))
    then A j else -B j

theorem orderOracle_eq (A B : ι → ℝ) (tie : α → ℕ) (htie : Function.Injective tie)
    (z : GramSpace F hF) :
    orderOracle F A B tie (psi F hF z) = psi F hF (oracle F hF A B tie z) := by
  rw [orderOracle_formula F A B tie htie]
  apply congrArg (embed F)
  funext j
  have hp : (∑ i, gram F j i * (z : ι → ℝ) i) =
      (embed F z) (F.tail j) - (embed F z) (F.head j) :=
    (generator_price F z j).symm.trans (inner_generator F j _)
  simp only [oracle, hp, sub_neg, sub_eq_zero]
  rfl

theorem oracle_minimizes (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j)
    (tie : α → ℕ) (htie : Function.Injective tie) (z : GramSpace F hF) :
    oracle F hF A B tie z ∈ box F hF A B ∧
    ∀ x ∈ box F hF A B, inner ℝ (oracle F hF A B tie z) z ≤ inner ℝ x z := by
  obtain ⟨hmem, hmin⟩ := orderOracle_minimizes F hF A B hAB tie htie (psi F hF z)
  rw [orderOracle_eq F hF A B tie htie z] at hmem hmin
  refine ⟨?_, fun x hx => hmin _ ((psi_bijOn F hF A B).1 hx)⟩
  rw [basePolytope_eq_image F hF A B] at hmem
  obtain ⟨x, hx, he⟩ := hmem
  have he' := embed_injective F hF he
  exact he' ▸ hx

theorem oracle_positive (A B : ι → ℝ) (tie : α → ℕ) (z : GramSpace F hF) (j : ι)
    (hp : 0 < ∑ i, gram F j i * (z : ι → ℝ) i) :
    (oracle F hF A B tie z : ι → ℝ) j = -B j := by
  simp only [oracle, not_lt_of_ge hp.le, ne_of_gt hp, false_and, or_self, if_false]

theorem oracle_negative (A B : ι → ℝ) (tie : α → ℕ) (z : GramSpace F hF) (j : ι)
    (hp : (∑ i, gram F j i * (z : ι → ℝ) i) < 0) :
    (oracle F hF A B tie z : ι → ℝ) j = A j := by
  simp only [oracle, hp, true_or, if_true]

theorem oracle_zero_lower_iff (A B : ι → ℝ) (hAB : ∀ j, 0 < A j + B j)
    (tie : α → ℕ) (htie : Function.Injective tie) (z : GramSpace F hF) (j : ι)
    (hp : (∑ i, gram F j i * (z : ι → ℝ) i) = 0) :
    (oracle F hF A B tie z : ι → ℝ) j = -B j ↔ tie (F.head j) < tie (F.tail j) := by
  have hab : A j ≠ -B j := by linarith [hAB j]
  have ht : tie (F.tail j) ≠ tie (F.head j) := fun he => (F.adjacent j).ne (htie he)
  simp only [oracle, hp, lt_self_iff_false, true_and, false_or]
  by_cases hlt : tie (F.tail j) < tie (F.head j)
  · simp only [if_pos hlt, hab, false_iff]
    omega
  · simp only [if_neg hlt, true_iff]
    omega

end GramSpace
end
end SPLP.Forest

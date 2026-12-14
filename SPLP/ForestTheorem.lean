/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestLabels
import SPLP.ForestValues

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

theorem orderOracle_formula (F : OrientedGraph α ι) (A B : ι → ℝ)
    (tie : α → ℕ) (htie : Function.Injective tie) (y : EuclideanSpace ℝ α) :
    orderOracle F A B tie y = embed F (fun j =>
      if y (F.tail j) < y (F.head j) ∨
          (y (F.tail j) = y (F.head j) ∧ tie (F.tail j) < tie (F.head j))
      then A j else -B j) := by
  rw [orderOracle, greedy_eq_embed F A B _ (Block.sortedRank_injective y tie htie)]
  apply congrArg (embed F)
  funext j
  exact sorted_edge_choice F A B y tie _ (Block.sortedRank_sorted y tie htie) j

theorem greedy_start (F : OrientedGraph α ι) (A B : ι → ℝ) (rank : α → ℕ)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank (F.tail j) < rank (F.head j)) :
    greedyVertex (setFunction F A B) rank = embed F A := by
  rw [greedy_eq_embed F A B rank hrank]
  apply congrArg (embed F)
  funext j
  exact if_pos (hfirst j)

/-- The general forest-family claims of `lem:forest`, for the literal
oriented graph and edge powers. No connectedness or positive edge count is
assumed. The matching/star identifications are `forest_special_cases` below. -/
theorem forest_family {r : ℕ} (F : OrientedGraph α (Fin r)) (hF : F.graph.IsAcyclic)
    {c : ℕ} (hc : 3 ≤ c) :
    let B : Fin r → ℝ := fun j => (c : ℝ) ^ (j.val + 1)
    let f := powersFunction F (c : ℝ)
    (∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) ∧
    f ∅ = 0 ∧ f Finset.univ = 0 ∧
    (∀ S, ∃ a : ℕ, f S = a ∧ a ≤ ∑ j : Fin r, c ^ (j.val + 1) ∧ a < 2 * c ^ r) ∧
    (∑ j : Fin r, c ^ (j.val + 1)) < 2 * c ^ r ∧
    (∀ S, f S = (∑ j, if F.tail j ∈ S ∨ F.head j ∈ S then 1 + B j else 0) -
      ∑ v ∈ S, modularVector F (fun _ => 1) B v) ∧
    LinearIndependent ℝ (generator F) ∧ Function.Injective (embed F) ∧
    basePolytope f = embed F '' coordinateBox (fun _ => 1) B ∧
    affineSpan ℝ (basePolytope f) = (Submodule.span ℝ (Set.range (generator F))).toAffineSubspace ∧
    (0 : EuclideanSpace ℝ α) ∈ intrinsicInterior ℝ (basePolytope f) ∧
    (∀ S, f ∅ ≤ f S ∧ f Finset.univ ≤ f S) ∧
    (0 : EuclideanSpace ℝ α) ∈ basePolytope f ∧
    (∀ x ∈ basePolytope f, ‖(0 : EuclideanSpace ℝ α)‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope f, ‖x‖ ≤ ‖(0 : EuclideanSpace ℝ α)‖ → x = 0) ∧
    (∀ rank : α → ℕ, Function.Injective rank →
      greedyVertex f rank = embed F (fun j => if rank (F.tail j) < rank (F.head j) then 1 else -B j)) ∧
    (basePolytope f).extremePoints ℝ = embed F '' {s | ∀ j, s j = -B j ∨ s j = 1} ∧
    ((basePolytope f).extremePoints ℝ).ncard = 2 ^ r ∧
    (∀ tie : α → ℕ, Function.Injective tie → ∀ y : EuclideanSpace ℝ α,
      orderOracle F (fun _ => 1) B tie y = embed F (fun j =>
        if y (F.tail j) < y (F.head j) ∨
            (y (F.tail j) = y (F.head j) ∧ tie (F.tail j) < tie (F.head j))
        then 1 else -B j)) ∧
    (∀ tie : α → ℕ, Function.Injective tie → ∀ y : EuclideanSpace ℝ α,
      orderOracle F (fun _ => 1) B tie y ∈ basePolytope f ∧
        ∀ x ∈ basePolytope f, inner ℝ (orderOracle F (fun _ => 1) B tie y) y ≤ inner ℝ x y) ∧
    (∀ rank : α → ℕ, Function.Injective rank → (∀ j, rank (F.tail j) < rank (F.head j)) →
      greedyVertex f rank = embed F (fun _ => 1)) ∧
    (∃ rank : α → ℕ, Function.Injective rank ∧ ∀ j, rank (F.tail j) < rank (F.head j)) ∧
    (∃ rank : α → ℕ, Function.Injective rank ∧ ∀ j, rank (F.head j) < rank (F.tail j)) := by
  intro B f
  have hB : ∀ j, 0 < B j := by intro j; dsimp [B]; positivity
  have hA : ∀ _j : Fin r, (0 : ℝ) < 1 := fun _ => zero_lt_one
  have hAB : ∀ j, 0 < 1 + B j := fun j => by linarith [hB j]
  obtain ⟨hz, hmin, huniq⟩ := minimumNorm_unique F (fun _ => 1) B
    (fun j => (hA j).le) (fun j => (hB j).le)
  refine ⟨setFunction_submodular F _ _ (fun j => (hAB j).le), setFunction_empty F _ _,
    setFunction_univ F _ _, powersFunction_values F hc, ?_, coverage_formula F _ _,
    generators_independent F hF, embed_injective F hF, basePolytope_eq_image F hF _ _,
    basePolytope_affineSpan F hF _ _ hA hB, zero_mem_intrinsicInterior F hF _ _ hA hB,
    ?_, hz, hmin, huniq, ?_, basePolytope_extremePoints F hF _ _ (fun j => (hAB j).le),
    ?_, orderOracle_formula F _ _, ?_, greedy_start F _ _,
    exists_starting_order F hF, exists_lower_tie_order F hF⟩
  · exact_mod_cast Star.sum_powers_lt (c := (c : ℝ)) (by exact_mod_cast (show 2 ≤ c by omega)) r
  · intro S
    have h := setFunction_nonneg F (fun _ => 1) B (fun j => (hA j).le) (fun j => (hB j).le) S
    simpa only [f, powersFunction, setFunction_empty, setFunction_univ] using And.intro h h
  · intro rank hrank
    exact greedy_eq_embed F _ _ rank hrank
  · simpa only [f, powersFunction, Fintype.card_fin] using
      number_of_vertices F hF (fun _ => 1) B hAB
  · exact orderOracle_minimizes F hF _ _ (fun j => (hAB j).le)

/-- Part (4) of the forest lemma: canonical matching and star orientations,
their ground-set sizes, literal family identities, and exact Gram matrices. -/
theorem forest_special_cases (c : ℝ) (b : ℕ) :
    Fintype.card (Fin (b + 1) ⊕ Fin (b + 1)) = 2 * (b + 1) ∧
    Fintype.card (Option (Fin (b + 1))) = b + 2 ∧
    powersFunction (matching (Fin (b + 1))) c = Matching.setFunction c b ∧
    powersFunction (star (Fin (b + 1))) c = Star.setFunction c b ∧
    (∀ i j : Fin (b + 1), inner ℝ (generator (matching (Fin (b + 1))) i)
      (generator (matching (Fin (b + 1))) j) = if i = j then 2 else 0) ∧
    (∀ i j : Fin (b + 1), inner ℝ (generator (star (Fin (b + 1))) i)
      (generator (star (Fin (b + 1))) j) = if i = j then 2 else 1) := by
  refine ⟨?_, ?_, matching_family c b, star_family c b, matching_gram, star_gram⟩
  · simp; omega
  · simp

end
end SPLP.Forest

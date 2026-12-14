/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarRatioTransfer
import SPLP.ForestCoordinateTheorem

namespace SPLP.Star
noncomputable section
open scoped Classical
open Counter
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coefficient space with the star's actual `I+J` inner product. -/
abbrev GramCoordinates (ι : Type) [Fintype ι] :=
  Forest.GramSpace (Forest.star ι) (Forest.star_acyclic ι)

def toGram : EuclideanSpace ℝ ι ≃ₗ[ℝ] GramCoordinates ι where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev gramEmbedding : GramCoordinates ι →ₗ[ℝ] Space ι :=
  Forest.GramSpace.psi (Forest.star ι) (Forest.star_acyclic ι)

theorem gramEmbedding_toGram (x : EuclideanSpace ℝ ι) : gramEmbedding (toGram x) = embedding x :=
  Forest.star_embed (WithLp.ofLp x)

theorem gram_inner (x y : EuclideanSpace ℝ ι) :
    inner ℝ (toGram x) (toGram y) = inner ℝ x y + total x * total y := by
  rw [Forest.GramSpace.inner_eq, gramEmbedding_toGram, gramEmbedding_toGram, inner_embedding]

theorem gramEmbedding_injective : Function.Injective (gramEmbedding (ι := ι)) :=
  Forest.GramSpace.psi_injective _ _

theorem gramEmbedding_image (C : Set (EuclideanSpace ℝ ι)) :
    gramEmbedding '' (toGram '' C) = embedding '' C := by
  rw [Set.image_image]
  have he : (fun x : EuclideanSpace ℝ ι => gramEmbedding (toGram x)) = embedding :=
    funext gramEmbedding_toGram
  rw [he]

def gramOracle (c : ℝ) (b : ℕ) (z : GramCoordinates (Fin (b + 1))) : GramCoordinates (Fin (b + 1)) :=
  toGram (boxOracle c b (price b (gramEmbedding z)))

theorem gramOracle_commutes (c : ℝ) (b : ℕ) (z : GramCoordinates (Fin (b + 1))) :
    oracle c b (gramEmbedding z) = gramEmbedding (gramOracle c b z) := by
  rw [gramOracle, gramEmbedding_toGram, oracle_eq_price]

/-- This is the printed coordinate oracle, with lower endpoints chosen at zero. -/
theorem gramOracle_formula (c : ℝ) (b : ℕ) (x : EuclideanSpace ℝ (Fin (b + 1))) :
    gramOracle c b (toGram x) = toGram (vertex (widths c b)
      (Finset.univ.filter (fun j => 0 ≤ x j + total x))) := by
  unfold gramOracle
  rw [gramEmbedding_toGram]
  apply congrArg toGram
  apply congrArg (vertex (widths c b))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 ≤ total x - -x j ↔ 0 ≤ x j + total x
  constructor <;> intro h <;> linarith

theorem gramOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (z : GramCoordinates (Fin (b + 1))) :
    gramOracle c b z ∈ toGram '' box c b ∧
    ∀ x ∈ toGram '' box c b, inner ℝ (gramOracle c b z) z ≤ inner ℝ x z := by
  obtain ⟨hmem, hmin⟩ := boxOracle_minimizes hc b (price b (gramEmbedding z))
  refine ⟨⟨_, hmem, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change inner ℝ (gramEmbedding (gramOracle c b z)) (gramEmbedding z) ≤
    inner ℝ (gramEmbedding (toGram x)) (gramEmbedding z)
  rw [gramOracle, gramEmbedding_toGram, gramEmbedding_toGram,
    inner_embedding_price, inner_embedding_price]
  exact hmin x hx

def gramMapRun {c : ℝ} {b N : ℕ}
    (run : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) N) :
    WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N where
  point m := gramEmbedding (run.point m)
  corral m := gramEmbedding '' run.corral m
  minorCount := run.minorCount
  initial := by rw [run.initial, gramEmbedding_toGram]
  initial_corral := by rw [run.initial_corral, Set.image_singleton, gramEmbedding_toGram]
  step m hm := (Forest.GramSpace.transfer (Forest.star (Fin (b + 1)))
    (Forest.star_acyclic _)).majorCycle_map (oracle := gramOracle c b) (oracle' := oracle c b)
      (gramOracle_commutes c b) (run.step m hm)
  terminal := by
    rw [gramOracle_commutes]
    exact run.terminal

theorem gramMapRun_point {c : ℝ} {b N : ℕ}
    (run : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) N) (m : ℕ) :
    (gramMapRun run).point m = gramEmbedding (run.point m) := rfl

theorem gramMapRun_corral {c : ℝ} {b N : ℕ}
    (run : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) N) (m : ℕ) :
    (gramMapRun run).corral m = gramEmbedding '' run.corral m := rfl

theorem gramMapRun_minorCount {c : ℝ} {b N : ℕ}
    (run : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) N) :
    (gramMapRun run).minorCount = run.minorCount := rfl

theorem gram_wolfe_exists {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    Nonempty (WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) (2 ^ b)) := by
  have hr : WolfeRun (oracle c b) (gramEmbedding (toGram (vertex (widths c b) ∅))) (2 ^ b) := by
    rw [gramEmbedding_toGram]
    exact explicitWolfeRun hc b
  exact ⟨(Forest.GramSpace.transfer (Forest.star (Fin (b + 1))) (Forest.star_acyclic _)).pullbackRun
    (Forest.GramSpace.coefficients _ _) (Forest.GramSpace.coefficients_leftInverse _ _)
    (gramOracle_commutes c b) hr⟩

theorem gram_wolfe_matches_box {c : ℝ} (hc : 3 ≤ c) {b N M : ℕ}
    (boxrun : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) N)
    (starrun : WolfeRun (gramOracle c b) (toGram (vertex (widths c b) ∅)) M) :
    N = 2 ^ b ∧ M = 2 ^ b ∧
    (∀ m ≤ 2 ^ b, starrun.corral m = toGram '' boxrun.corral m ∧
      starrun.point m = toGram (transformedPoint (boxrun.point m))) ∧
    (∀ m < 2 ^ b, starrun.minorCount m = boxrun.minorCount m ∧
      gramOracle c b (starrun.point m) = toGram (boxOracle c b (boxrun.point m))) := by
  obtain ⟨hN, hM, hs, ho⟩ := wolfe_matches_box hc boxrun (gramMapRun starrun)
  refine ⟨hN, hM, ?_, ?_⟩
  · intro m hm
    constructor
    · apply Set.image_injective.mpr gramEmbedding_injective
      rw [gramEmbedding_image]
      exact (hs m hm).1
    · apply gramEmbedding_injective
      rw [gramEmbedding_toGram]
      exact (hs m hm).2
  · intro m hm
    refine ⟨(ho m hm).1, ?_⟩
    apply gramEmbedding_injective
    rw [← gramOracle_commutes, gramEmbedding_toGram]
    exact (ho m hm).2

end
end SPLP.Star

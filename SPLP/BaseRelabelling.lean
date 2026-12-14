/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GreedyOrder
import SPLP.WolfePullback
import SPLP.BlockVertices

/-! Coordinate permutations transport the literal subset-inequality base,
sorted greedy marginals, and every legal Wolfe execution. -/
namespace SPLP.Relabel
noncomputable section
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def coordinates (e : α ≃ β) : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem coordinates_apply (e : α ≃ β) (x : EuclideanSpace ℝ α) (j : β) :
    coordinates e x j = x (e.symm j) := rfl

def function (e : α ≃ β) (f : Finset α → ℝ) (S : Finset β) : ℝ := f (S.image e.symm)

omit [Fintype α] [Fintype β] in
theorem submodular (e : α ≃ β) (f : Finset α → ℝ)
    (hf : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) :
    ∀ S T, function e f (S ∪ T) + function e f (S ∩ T) ≤ function e f S + function e f T := by
  intro S T
  simpa only [function, Finset.image_union, Finset.image_inter _ _ e.symm.injective] using
    hf (S.image e.symm) (T.image e.symm)

omit [DecidableEq β] in
theorem subset_sum (e : α ≃ β) (x : EuclideanSpace ℝ α) (S : Finset β) :
    (∑ j ∈ S, coordinates e x j) = ∑ i ∈ S.image e.symm, x i := by
  rw [Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ h => e.symm.injective h

theorem base_mem (e : α ≃ β) (f : Finset α → ℝ) (x : EuclideanSpace ℝ α) :
    coordinates e x ∈ basePolytope (function e f) ↔ x ∈ basePolytope f := by
  have huniv : Finset.univ.image e.symm = (Finset.univ : Finset α) := by ext; simp
  change ((∑ j, coordinates e x j) = function e f Finset.univ ∧ _) ↔ _
  rw [subset_sum, function, huniv]
  constructor
  · rintro ⟨htotal, h⟩
    refine ⟨htotal, fun S => ?_⟩
    have hs := h (S.image e)
    simpa only [subset_sum, function, Finset.image_image, Equiv.symm_comp_self,
      Finset.image_id] using hs
  · rintro ⟨htotal, h⟩
    exact ⟨htotal, fun S => by simpa only [subset_sum, function] using h (S.image e.symm)⟩

theorem base_image (e : α ≃ β) (f : Finset α → ℝ) :
    basePolytope (function e f) = coordinates e '' basePolytope f := by
  ext y
  obtain ⟨x, rfl⟩ := (coordinates e).surjective y
  rw [base_mem, Set.mem_image]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, he⟩ => (coordinates e).injective he ▸ hz⟩

omit [DecidableEq β] in
theorem prefix_image (e : α ≃ β) (rank : β → ℕ) (j : β) :
    (orderPrefix rank j).image e.symm = orderPrefix (rank ∘ e) (e.symm j) := by
  ext i
  simp [orderPrefix, e.symm_apply_eq]

theorem greedy (e : α ≃ β) (f : Finset α → ℝ) (rank : β → ℕ) :
    greedyVertex (function e f) rank = coordinates e (greedyVertex f (rank ∘ e)) := by
  ext j
  simp only [greedyVertex, coordinates_apply, PiLp.toLp_apply, function,
    Finset.image_insert, prefix_image]

def oracle (f : Finset α → ℝ) (tie : α → ℕ) (x : EuclideanSpace ℝ α) : EuclideanSpace ℝ α :=
  greedyVertex f (Block.sortedRank x tie)

omit [DecidableEq α] [DecidableEq β] in
theorem sortedRank (e : α ≃ β) (x : EuclideanSpace ℝ α) (tie : β → ℕ) (i : α) :
    Block.sortedRank (coordinates e x) tie (e i) = Block.sortedRank x (tie ∘ e) i := by
  have h : (Finset.univ.filter (fun j => Block.keyBefore (coordinates e x) tie j (e i))).image e.symm =
      Finset.univ.filter (fun j => Block.keyBefore x (tie ∘ e) j i) := by
    ext j
    simp [Block.keyBefore, e.symm_apply_eq]
  unfold Block.sortedRank
  rw [← h, Finset.card_image_of_injective _ e.symm.injective]

theorem oracle_commutes (e : α ≃ β) (f : Finset α → ℝ) (tie : β → ℕ)
    (x : EuclideanSpace ℝ α) :
    oracle (function e f) tie (coordinates e x) = coordinates e (oracle f (tie ∘ e) x) := by
  unfold oracle
  rw [greedy]
  congr 2
  funext i
  exact sortedRank e x tie i

def transfer (e : α ≃ β) : AffineNormTransfer (EuclideanSpace ℝ α) (EuclideanSpace ℝ β) where
  map := (coordinates e).toLinearEquiv.toLinearMap.toAffineMap
  scale := 1
  offset := 0
  scale_pos := zero_lt_one
  inner_eq x y := by
    simp only [one_mul, add_zero]
    exact (coordinates e).inner_map_map x y

theorem extreme (e : α ≃ β) (f : Finset α → ℝ) {x : EuclideanSpace ℝ α}
    (hx : x ∈ (basePolytope f).extremePoints ℝ) :
    coordinates e x ∈ (basePolytope (function e f)).extremePoints ℝ := by
  rw [base_image]
  change coordinates e x ∈ ((transfer e).map '' basePolytope f).extremePoints ℝ
  rw [extremePoints_affine_image _ (transfer e).injective]
  exact Set.mem_image_of_mem _ hx

theorem oracle_minimizes (e : α ≃ β) (f : Finset α → ℝ) (tie : β → ℕ)
    (h : ∀ x, oracle f (tie ∘ e) x ∈ basePolytope f ∧
      ∀ z ∈ basePolytope f, inner ℝ (oracle f (tie ∘ e) x) x ≤ inner ℝ z x) :
    ∀ y, oracle (function e f) tie y ∈ basePolytope (function e f) ∧
      ∀ z ∈ basePolytope (function e f),
        inner ℝ (oracle (function e f) tie y) y ≤ inner ℝ z y := by
  intro y
  obtain ⟨x, rfl⟩ := (coordinates e).surjective y
  rw [oracle_commutes, base_mem]
  refine ⟨(h x).1, ?_⟩
  intro z hz
  obtain ⟨w, rfl⟩ := (coordinates e).surjective z
  rw [(coordinates e).inner_map_map, (coordinates e).inner_map_map]
  exact (h x).2 w ((base_mem e f w).mp hz)

/-- Existence and universality transport together; arbitrary target runs
are pulled back, rather than assumed to have the exhibited trajectory. -/
theorem exact_runs (e : α ≃ β) (f : Finset α → ℝ) (tie : β → ℕ)
    (start : EuclideanSpace ℝ α) (N : ℕ)
    (hex : Nonempty (WolfeRun (oracle f (tie ∘ e)) start N))
    (hall : ∀ M, WolfeRun (oracle f (tie ∘ e)) start M → M = N) :
    Nonempty (WolfeRun (oracle (function e f) tie) (coordinates e start) N) ∧
      ∀ M, WolfeRun (oracle (function e f) tie) (coordinates e start) M → M = N := by
  refine ⟨⟨(transfer e).mapRun (oracle_commutes e f tie) hex.some⟩, ?_⟩
  intro M run
  exact hall M ((transfer e).pullbackRun (coordinates e).symm
    (coordinates e).symm_apply_apply (oracle_commutes e f tie) run)

/-- Literal base membership, globally minimizing sorted greedy oracle,
an actual execution, and the duration of every completed legal execution. -/
structure ExecutionCertificate (f : Finset α → ℝ) (tie : α → ℕ)
    (start : EuclideanSpace ℝ α) (N : ℕ) : Prop where
  initial_extreme : start ∈ (basePolytope f).extremePoints ℝ
  minimizes : ∀ y, oracle f tie y ∈ basePolytope f ∧
    ∀ z ∈ basePolytope f, inner ℝ (oracle f tie y) y ≤ inner ℝ z y
  exists_run : Nonempty (WolfeRun (oracle f tie) start N)
  every_run : ∀ M, WolfeRun (oracle f tie) start M → M = N

theorem executionCertificate (e : α ≃ β) (f : Finset α → ℝ) (tie : β → ℕ)
    (start : EuclideanSpace ℝ α) (N : ℕ)
    (h : ExecutionCertificate f (tie ∘ e) start N) :
    ExecutionCertificate (function e f) tie (coordinates e start) N := by
  obtain ⟨hex, hall⟩ := exact_runs e f tie start N h.exists_run h.every_run
  exact ⟨extreme e f h.initial_extreme, oracle_minimizes e f tie h.minimizes, hex, hall⟩

end
end SPLP.Relabel

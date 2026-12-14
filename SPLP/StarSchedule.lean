/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarTheorem

namespace SPLP.Star
noncomputable section
open Counter

/-- The exact number of affine projections in one star major cycle agrees
with that in the box, including the unique deletion in every two-step cycle. -/
theorem major_count_matches_box {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {C₀ : Set (EuclideanSpace ℝ (Fin (b + 1)))} {y₀ : EuclideanSpace ℝ (Fin (b + 1))}
    {C₁ : Set (Space (Fin (b + 1)))} {y₁ : Space (Fin (b + 1))} {n₀ n₁ : ℕ}
    (boxrun : WolfeMajorCycle (boxOracle c b) (corralSet c b m) (closedPoint c b m) C₀ y₀ n₀)
    (starrun : WolfeMajorCycle (oracle c b) (corral c b m) (point c b m) C₁ y₁ n₁) : n₁ = n₀ := by
  obtain ⟨B₀, u₀, h₀, _, _⟩ := Counter.counter_major_reindexed hc hm boxrun
  obtain ⟨B₁, u₁, h₁, _, _⟩ := star_major_reindexed hc hm starrun
  have grow (hg : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) : n₁ = n₀ := by
    have hn₀ := ((counter_minor_grow hc hm hg).2 B₀ u₀ n₀ h₀).2.1
    have hn₁ := ((star_minor_grow hc hm hg).2 B₁ u₁ n₁ h₁).2.1
    omega
  rcases counter_increment hm with ⟨_, _, _, hgrow⟩ | ⟨ν, hν, hmax, _, hcases⟩
  · exact grow hgrow
  · rcases hcases with ⟨hactive, _⟩ | ⟨_, _, _, hgrow⟩
    · let v : {j : Fin (b + 1) // j ∈ corralIndices b m} := ⟨ν, hactive⟩
      have hn₀ := ((counter_minor_replace hc hm v hν hmax).2 B₀ u₀ n₀ h₀).2.1
      have hn₁ := ((star_minor_replace hc hm v hν hmax).2 B₁ u₁ n₁ h₁).2.1
      omega
    · exact grow hgrow

theorem wolfe_matches_box {c : ℝ} (hc : 3 ≤ c) {b N M : ℕ}
    (boxrun : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) N)
    (starrun : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) M) :
    N = 2 ^ b ∧ M = 2 ^ b ∧
    (∀ m ≤ 2 ^ b, starrun.corral m = embedding '' boxrun.corral m ∧
      starrun.point m = embedding (transformedPoint (boxrun.point m))) ∧
    (∀ m < 2 ^ b, starrun.minorCount m = boxrun.minorCount m ∧
      oracle c b (starrun.point m) = embedding (boxOracle c b (boxrun.point m))) := by
  have hN := Counter.wolfeRun_length hc boxrun
  have hM := wolfeRun_length hc starrun
  have hb : ∀ m ≤ 2 ^ b, boxrun.point m = closedPoint c b m ∧ boxrun.corral m = corralSet c b m := by
    intro m hm
    exact Counter.wolfeRun_prefix hc boxrun m (by omega) hm
  have hs : ∀ m ≤ 2 ^ b, starrun.point m = point c b m ∧ starrun.corral m = corral c b m := by
    intro m hm
    exact wolfeRun_prefix hc starrun m (by omega) hm
  refine ⟨hN, hM, ?_, ?_⟩
  · intro m hm
    rw [(hs m hm).1, (hs m hm).2, (hb m hm).1, (hb m hm).2]
    exact ⟨rfl, rfl⟩
  · intro m hm
    constructor
    · have bstep := boxrun.step m (by omega)
      have sstep := starrun.step m (by omega)
      rw [(hb m hm.le).1, (hb m hm.le).2] at bstep
      rw [(hs m hm.le).1, (hs m hm.le).2] at sstep
      exact major_count_matches_box hc hm bstep sstep
    · rw [(hs m hm.le).1, (hb m hm.le).1, oracle_point hc hm, closedPoint_oracle hc hm]

def terminalVertices (c : ℝ) (b : ℕ) : Option (Fin (b + 1)) → Space (Fin (b + 1)) :=
  embedding ∘ Counter.terminalVertices c b

theorem terminal_affineIndependent {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    AffineIndependent ℝ (terminalVertices c b) :=
  (Counter.terminal_affineIndependent hc b).map' embedding.toAffineMap embedding_injective

theorem terminal_weights_combination {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (∑ i, terminalWeights c b i • terminalVertices c b i) = 0 := by
  have h := congrArg embedding (Counter.terminalWeights_combination hc b)
  simpa only [map_sum, map_smul, map_zero, terminalVertices, Function.comp_apply] using h

theorem terminal_weights_unique {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (w : Option (Fin (b + 1)) → ℝ) (hs : ∑ i, w i = 1)
    (hp : ∑ i, w i • terminalVertices c b i = 0) : w = terminalWeights c b := by
  funext i
  exact (terminal_affineIndependent hc b).eq_of_sum_eq_sum
    (hs.trans (terminalWeights_sum c b).symm)
    (hp.trans (terminal_weights_combination hc b).symm) i (Finset.mem_univ _)

/-- The terminal part of the star proposition: the actual terminal corral
is the printed family and its unique positive weights equal the box weights. -/
theorem star_terminal {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j))
    (run : WolfeRun (orderOracle c b tie) (greedyVertex (setFunction c b) rank) N) :
    N = 2 ^ b ∧ run.point N = 0 ∧ run.corral N = Set.range (terminalVertices c b) ∧
    (run.corral N).ncard = b + 2 ∧
    (∀ i, 0 < terminalWeights c b i) ∧ (∑ i, terminalWeights c b i = 1) ∧
    (∑ i, terminalWeights c b i • terminalVertices c b i = run.point N) ∧
    (∀ w, (∑ i, w i = 1) → (∑ i, w i • terminalVertices c b i = run.point N) → w = terminalWeights c b) := by
  revert run
  rw [greedy_start c b rank hrank hfirst]
  intro run
  obtain ⟨hN, hp, _, hz⟩ := (orderBased_wolfe_exact hc b tie hinj htie).2 N run
  have hC : run.corral N = Set.range (terminalVertices c b) := by
    rw [(hp N le_rfl).2, hN, terminalVertices, Set.range_comp]
    change embedding '' corralSet c b (2 ^ b) = embedding '' Set.range (Counter.terminalVertices c b)
    rw [Counter.terminalCorral_range]
    rfl
  refine ⟨hN, hz, hC, ?_, terminalWeights_pos hc b, terminalWeights_sum c b, ?_, ?_⟩
  · rw [hC, Set.ncard_range_of_injective (terminal_affineIndependent hc b).injective,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  · rw [hz]
    exact terminal_weights_combination hc b
  · intro w hs hw
    rw [hz] at hw
    exact terminal_weights_unique hc b w hs hw

end
end SPLP.Star

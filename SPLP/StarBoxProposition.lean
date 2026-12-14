/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarRunTransfer
import SPLP.MatchingTheorem

namespace SPLP.Star
noncomputable section
open Counter
open scoped Classical

theorem star_major_schedule {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {C' : Set (Space (Fin (b + 1)))} {y' : Space (Fin (b + 1))} {n : ℕ}
    (run : WolfeMajorCycle (oracle c b) (corral c b m) (point c b m) C' y' n) :
    (growthTime m ∧ n = 1 ∧ C' =
      insert (embedding (vertex (widths c b) (entering b m))) (corral c b m)) ∨
    (¬growthTime m ∧ n = 2 ∧ ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b m},
      ν.val ∈ zeroBits b m ∧ (∀ r ∈ zeroBits b m, r ≤ ν.val) ∧
      C' = insert (embedding (vertex (widths c b) (entering b m)))
        (corral c b m \ {embedding (vertex (widths c b) (corralSupport b m ν.val))})) := by
  obtain ⟨B, u, hminor, hC, _⟩ := star_major_reindexed hc hm run
  rcases counter_schedule hm with ⟨hg, hfamily⟩ | ⟨hg, ν, hν, hmax, _⟩
  · obtain ⟨hB, hn, _⟩ := (star_minor_grow hc hm hfamily).2 B u n hminor
    refine Or.inl ⟨hg, hn, ?_⟩
    rw [← hC, hB, cycle_maintained, maintainedSet_univ, enlarged_range c hm,
      Set.image_insert_eq]
    rfl
  · obtain ⟨hB, hn, _⟩ := (star_minor_replace hc hm ν hν hmax).2 B u n hminor
    refine Or.inr ⟨hg, hn, ν, hν, hmax, ?_⟩
    rw [← hC, hB, cycle_maintained, survivorSet hc hm ν hν hmax,
      corralSet_increment_replace hc hm hν hmax ν.property, Set.image_insert_eq,
      Set.image_sdiff embedding_injective, Set.image_singleton]
    rfl

theorem entering_vertices_range (b : ℕ) (c : ℝ) :
    (fun t => embedding (vertex (widths c b) (entering b t))) '' Set.Iio (2 ^ b) =
      embedding '' (vertex (widths c b) '' {S : Finset (Fin (b + 1)) | 0 ∈ S}) := by
  rw [← Matching.entering_range b, Set.image_image, Set.image_image]

theorem entering_vertices_injective {c : ℝ} (hc : 3 ≤ c) {b s t : ℕ}
    (hs : s < 2 ^ b) (ht : t < 2 ^ b)
    (he : embedding (vertex (widths c b) (entering b s)) =
      embedding (vertex (widths c b) (entering b t))) : s = t :=
  entering_injective hs ht ((vertex_injective (by linarith : 0 ≤ c) b) (embedding_injective he))

theorem terminal_weights_printed {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    terminalWeights c b none = c / (1 + c) ∧
    (∀ j : Fin (b + 1), j ≠ 0 → terminalWeights c b (some j) = 1 / (1 + c ^ (j.val + 1))) ∧
    terminalWeights c b (some 0) = 1 / (1 + c) -
      ∑ j ∈ Finset.univ.erase (0 : Fin (b + 1)), 1 / (1 + c ^ (j.val + 1)) := by
  refine ⟨Matching.terminal_start_weight hc b, ?_, ?_⟩
  · intro j hj
    simp only [terminalWeights, if_neg hj, widths, width, one_div]
  · simp [terminalWeights, widths, width, one_div]

theorem terminal_vertices_printed (c : ℝ) (b : ℕ) :
    Set.range (terminalVertices c b) =
      insert (embedding (vertex (widths c b) ∅))
        (insert (embedding (vertex (widths c b) {0}))
          ((fun j => embedding (vertex (widths c b) {0, j})) '' {j : Fin (b + 1) | j ≠ 0})) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Set.mem_insert _ _
    | some j =>
      by_cases hj : j = 0
      · subst j
        simp [terminalVertices, Counter.terminalVertices]
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  · rintro (rfl | rfl | ⟨j, _, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some 0, by simp [terminalVertices, Counter.terminalVertices]⟩
    · exact ⟨some j, rfl⟩

/-- All clauses of the star proposition, including the exact
deletion schedule, transformed iterates, binary enumeration and terminal
corral with its unique coefficients. Here `n=b+2`; allowing `b=0` also
covers the two-vertex star, beyond the printed `n>=3` range. -/
theorem star_box_proposition {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    greedyVertex (setFunction c b) rank ∈ (basePolytope (setFunction c b)).extremePoints ℝ ∧
    (∀ y, orderOracle c b tie y ∈ basePolytope (setFunction c b) ∧
      ∀ z ∈ basePolytope (setFunction c b), inner ℝ (orderOracle c b tie y) y ≤ inner ℝ z y) ∧
    (0 : Space (Fin (b + 1))) ∈ basePolytope (setFunction c b) ∧
    (∀ x ∈ basePolytope (setFunction c b), ‖(0 : Space (Fin (b + 1)))‖ ≤ ‖x‖) ∧
    Nonempty (WolfeRun (orderOracle c b tie) (greedyVertex (setFunction c b) rank) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (orderOracle c b tie) (greedyVertex (setFunction c b) rank) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = embedding (factor (closedPoint c b m) • closedPoint c b m +
          (1 - factor (closedPoint c b m)) • ones) ∧
        run.corral m = embedding '' corralSet c b m) ∧
      (∀ t < N, orderOracle c b tie (run.point t) = embedding (vertex (widths c b) (entering b t))) ∧
      (fun t => orderOracle c b tie (run.point t)) '' Set.Iio N =
        embedding '' (vertex (widths c b) '' {S : Finset (Fin (b + 1)) | 0 ∈ S}) ∧
      (∀ s < N, ∀ t < N, orderOracle c b tie (run.point s) = orderOracle c b tie (run.point t) → s = t) ∧
      (∀ t < N,
        ((∃ p : ℕ, t = 2 ^ p - 1) ∧ run.minorCount t = 1 ∧
          run.corral (t + 1) = insert (embedding (vertex (widths c b) (entering b t))) (run.corral t)) ∨
        (¬(∃ p : ℕ, t = 2 ^ p - 1) ∧ run.minorCount t = 2 ∧
          ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b t},
            ν.val ∈ zeroBits b t ∧ (∀ r ∈ zeroBits b t, r ≤ ν.val) ∧
            run.corral (t + 1) = insert (embedding (vertex (widths c b) (entering b t)))
              (run.corral t \ {embedding (vertex (widths c b) (corralSupport b t ν.val))}))) ∧
      run.point N = 0 ∧ run.corral N = Set.range (terminalVertices c b) ∧
      (run.corral N).ncard = b + 2 ∧
      (∀ i, 0 < terminalWeights c b i) ∧ (∑ i, terminalWeights c b i = 1) ∧
      (∑ i, terminalWeights c b i • terminalVertices c b i = run.point N) ∧
      (∀ w, (∑ i, w i = 1) → (∑ i, w i • terminalVertices c b i = run.point N) →
        w = terminalWeights c b) := by
  obtain ⟨hstart, horacle, hex, hall⟩ := star_counter hc b tie rank hinj htie hrank hfirst
  obtain ⟨hzmem, hzmin, _⟩ := minimumNorm_unique (by linarith : 0 ≤ c) b
  refine ⟨hstart, horacle, hzmem, hzmin, hex, ?_⟩
  intro N run
  obtain ⟨hN, henter, hstate, _, _⟩ := hall N run
  obtain ⟨_, hz, hC, hncard, hwpos, hws, hwp, hwu⟩ :=
    star_terminal hc tie rank hinj htie hrank hfirst run
  refine ⟨hN, hstate, henter, ?_, ?_, ?_, hz, hC, hncard, hwpos, hws, hwp, hwu⟩
  · calc
      _ = (fun t => embedding (vertex (widths c b) (entering b t))) '' Set.Iio N :=
        Set.image_congr henter
      _ = _ := by rw [hN]; exact entering_vertices_range b c
  · intro s hs t ht he
    rw [henter s hs, henter t ht] at he
    exact entering_vertices_injective hc (by omega) (by omega) he
  · intro t ht
    have hs := run.step t ht
    conv at hs => arg 1; rw [orderOracle_eq c b tie hinj htie]
    rw [(hstate t ht.le).1, (hstate t ht.le).2] at hs
    have hh := star_major_schedule hc (by omega) hs
    simpa only [growthTime_iff, (hstate t ht.le).2] using hh

end
end SPLP.Star

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCycleStep

namespace SPLP.Star
noncomputable section
open Counter

/-- In the growing case every legal correction run accepts in one projection
and returns the next explicit corral point. -/
theorem star_minor_grow {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (hgrow : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
    (∃ u, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m)
      Finset.univ u 1 ∧ weightedPoint (cycleVertices c b m) Finset.univ u = point c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n →
      B = Finset.univ ∧ n = 1 ∧ weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) := by
  have hset : maintainedSet (cycleVertices c b m) Finset.univ = corral c b (m + 1) := by
    rw [cycle_maintained, maintainedSet_univ, enlarged_range c hm]
    change embedding '' insert _ _ = embedding '' _
    rw [corralSet_increment_grow c hgrow]
  apply minorCorrection_at_corral (cycle_affineIndependent hc hm)
  rw [hset]
  exact Star.counter_corral hc (by omega)

/-- In the replacing case every legal correction run makes the unique ratio
step, deletes the designated vertex, and accepts its second projection. -/
theorem star_minor_replace {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m})
    (hν : ν.val ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν.val) :
    (∃ u, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m)
      (Finset.univ \ {some (some ν)}) u 2 ∧
      weightedPoint (cycleVertices c b m) (Finset.univ \ {some (some ν)}) u = point c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n →
      B = Finset.univ \ {some (some ν)} ∧ n = 2 ∧
        weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) := by
  have hp := cycle_affineIndependent hc hm
  have hνB := (Finset.mem_filter.mp hν).2.2
  have hmax' : ∀ j ∈ corralIndices b m, j ∉ Counter.ones b m → j ≤ ν.val := by
    intro j hj hjB
    have hjq := (Finset.mem_filter.mp hj).2
    have hq := (prefixLength_bounds hm).1
    have hj0 : j ≠ 0 := by intro h; subst j; simp at hjq; omega
    exact hmax j (by simp [zeroBits, hj0, hjB])
  have hcorral : IsCorralAt (maintainedSet (cycleVertices c b m)
      (Finset.univ \ {some (some ν)})) (point c b (m + 1)) := by
    rw [cycle_maintained, survivorSet hc hm ν hν hmax]
    change IsCorralAt (corral c b (m + 1)) _
    exact Star.counter_corral hc (by omega)
  have htail := minorCorrection_at_corral hp hcorral
    (mixWeights (cycleWarm c b m) (cycleProjection c b m) (cycleStep c b m ν.val))
  have hzneg := cycleProjection_pivot_neg hc hm ν hνB
  constructor
  · obtain ⟨u, hrun, hpoint⟩ := htail.1
    refine ⟨u, MinorCorrection.delete (cycleProjection_projection hc hm)
      ⟨some (some ν), Finset.mem_univ _, hzneg.le⟩ (cycle_step_exact hc hm ν hνB hmax').1
      (cycle_allowedDeletion hc hm ν hνB hmax') hrun, hpoint⟩
  · intro B u n run
    cases run with
    | accept hz hpos =>
      have heq := cycleProjection_unique hc hm hz
      have h := hpos (some (some ν)) (Finset.mem_univ _)
      rw [heq] at h
      linarith
    | @delete A w z θ D B u n hz _ hstep hdel hnext =>
      have heq := cycleProjection_unique hc hm hz
      subst z
      have hθ := hstep.unique (cycle_step_exact hc hm ν hνB hmax').1 (fun _ _ => rfl)
      subst θ
      have hD : D = {some (some ν)} := hdel.unique_zero
        (fun i _ => (cycle_step_exact hc hm ν hνB hmax').2 i)
      subst D
      obtain ⟨hB, hn, hpoint⟩ := htail.2 B u n hnext
      exact ⟨hB, by omega, hpoint⟩

/-- A faithful one-major-cycle result: a legal execution exists, and *every*
legal execution under either deletion convention returns the explicit next
corral and point after at most two affine projections. -/
theorem star_minor_cycle {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∃ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n ∧
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (cycleVertices c b m) B = corral c b (m + 1) ∧
      weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n →
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (cycleVertices c b m) B = corral c b (m + 1) ∧
      weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) := by
  have grow (hgrow : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
      (∃ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n ∧
        1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (cycleVertices c b m) B = corral c b (m + 1) ∧
        weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) ∧
      (∀ B u n, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n →
        1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (cycleVertices c b m) B = corral c b (m + 1) ∧
        weightedPoint (cycleVertices c b m) B u = point c b (m + 1)) := by
    have hset : maintainedSet (cycleVertices c b m) Finset.univ = corral c b (m + 1) := by
      rw [cycle_maintained, maintainedSet_univ, enlarged_range c hm]
      change embedding '' insert _ _ = embedding '' _
      rw [corralSet_increment_grow c hgrow]
    have h := star_minor_grow hc hm hgrow
    constructor
    · obtain ⟨u, hu, hpoint⟩ := h.1
      exact ⟨Finset.univ, u, 1, hu, le_rfl, by omega, hset, hpoint⟩
    · intro B u n hrun
      obtain ⟨rfl, rfl, hpoint⟩ := h.2 B u n hrun
      exact ⟨le_rfl, by omega, hset, hpoint⟩
  rcases counter_increment hm with ⟨_, _, _, hgrow⟩ | ⟨ν, hν, hmax, _, hcases⟩
  · exact grow hgrow
  · rcases hcases with ⟨hactive, _⟩ | ⟨_, _, _, hgrow⟩
    · let v : {j : Fin (b + 1) // j ∈ corralIndices b m} := ⟨ν, hactive⟩
      have h := star_minor_replace hc hm v hν hmax
      constructor
      · obtain ⟨u, hu, hpoint⟩ := h.1
        exact ⟨Finset.univ \ {some (some v)}, u, 2, hu, by omega, le_rfl,
          (cycle_maintained c b m _).trans (congrArg (fun C => embedding '' C) (survivorSet hc hm v hν hmax)), hpoint⟩
      · intro B u n hrun
        obtain ⟨rfl, rfl, hpoint⟩ := h.2 B u n hrun
        exact ⟨by omega, le_rfl, (cycle_maintained c b m _).trans (congrArg (fun C => embedding '' C) (survivorSet hc hm v hν hmax)), hpoint⟩
    · exact grow hgrow

end
end SPLP.Star

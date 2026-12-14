/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection
import SPLP.CounterCorrection
import SPLP.CounterIncrement

namespace SPLP.Counter
noncomputable section

abbrev CycleIndex (b m : ℕ) := Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m})

theorem vertex_injective {c : ℝ} (hc : 0 ≤ c) (b : ℕ) : Function.Injective (vertex (widths c b)) := by
  intro S T h
  apply Finset.ext
  intro r
  have hr := congrArg (fun v : EuclideanSpace ℝ (Fin (b + 1)) => v r) h
  have hd := width_pos hc (r.val + 1)
  change (1 - if r ∈ S then widths c b r else 0) = (1 - if r ∈ T then widths c b r else 0) at hr
  by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp_all [widths]
  all_goals linarith

theorem corralSet_increment_replace {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {ν : Fin (b + 1)} (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν)
    (hactive : ν ∈ corralIndices b m) :
    corralSet c b (m + 1) = insert (vertex (widths c b) (entering b m))
      (corralSet c b m \ {vertex (widths c b) (corralSupport b m ν)}) := by
  rw [corralSet, (corralFamily_increment_replace hm hν hmax hactive).1,
    Finset.coe_insert, Set.image_insert_eq, Finset.coe_erase,
    Set.image_sdiff (vertex_injective (show 0 ≤ c by linarith) b), Set.image_singleton]
  rfl

theorem corralSet_increment_grow (c : ℝ) {b m : ℕ}
    (hgrow : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
    corralSet c b (m + 1) = insert (vertex (widths c b) (entering b m)) (corralSet c b m) := by
  simp only [corralSet, hgrow, Finset.coe_insert, Set.image_insert_eq]

theorem survivorSet {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m})
    (hν : ν.val ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν.val) :
    maintainedSet (enlargedVertices c b m) (Finset.univ \ {some (some ν)}) = corralSet c b (m + 1) := by
  have hp := (enlarged_affineIndependent hc hm).injective
  have hne : vertex (widths c b) (entering b m) ≠ vertex (widths c b) (corralSupport b m ν.val) := by
    intro h
    have : (none : CycleIndex b m) = some (some ν) := hp h
    contradiction
  rw [maintainedSet, Finset.coe_sdiff, Set.image_sdiff hp, Finset.coe_univ,
    Set.image_univ, Finset.coe_singleton, Set.image_singleton, enlarged_range c hm,
    Set.insert_sdiff_of_notMem _ (by simpa [enlargedVertices, activeCorralVertices, indexedCorralVertices] using hne)]
  exact (corralSet_increment_replace hc hm hν hmax ν.property).symm

theorem projectedWeights_projection {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    AffineProjectionOn (enlargedVertices c b m) Finset.univ (projectedWeights c b m) := by
  refine ⟨projectedWeights_sum c hm, ?_⟩
  simpa only [maintainedSet_univ, weightedPoint, projectedWeights_combination hc hm] using
    (projected_affine_minimum hc hm).2.1

theorem projectedWeights_projection_unique {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {z : CycleIndex b m → ℝ} (hz : AffineProjectionOn (enlargedVertices c b m) Finset.univ z) :
    z = projectedWeights c b m := by
  apply funext
  intro i
  apply projection_weights_eq (enlarged_affineIndependent hc hm) hz (projectedWeights_sum c hm) ?_ i
    (Finset.mem_univ i)
  simpa only [maintainedSet_univ, weightedPoint, projectedWeights_combination hc hm] using
    (projected_affine_minimum hc hm).2.2

theorem counter_maximalStep {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) :
    MaximalFeasibleStep Finset.univ (warmWeights c b m) (projectedWeights c b m)
      (correctionRatio c b m ν.val) := by
  have h := correction_step_exact hc hm ν hνB hmax
  refine ⟨h.1.1.le, h.1.2.le, ?_, ?_⟩
  · intro i _
    exact (h.2.1 _ h.1.1.le).mpr le_rfl i
  · intro t ht _ hf
    apply (h.2.1 t ht).mp
    intro i
    exact hf i (Finset.mem_univ _)

theorem counter_allowedDeletion {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m) :
    AllowedDeletion Finset.univ
      (mixWeights (warmWeights c b m) (projectedWeights c b m) (correctionRatio c b m ν.val))
      {some (some ν)} := by
  refine ⟨Finset.singleton_nonempty _, ?_, Or.inl (Finset.card_singleton _)⟩
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, correctedWeights_zero_at_ratio hc hm ν hνB⟩

/-- In the growing case every legal correction run accepts in one projection
and returns the next explicit corral point. -/
theorem counter_minor_grow {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (hgrow : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
    (∃ u, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m)
      Finset.univ u 1 ∧ weightedPoint (enlargedVertices c b m) Finset.univ u = closedPoint c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n →
      B = Finset.univ ∧ n = 1 ∧ weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) := by
  have hset : maintainedSet (enlargedVertices c b m) Finset.univ = corralSet c b (m + 1) := by
    rw [maintainedSet_univ, enlarged_range c hm, corralSet_increment_grow c hgrow]
  apply minorCorrection_at_corral (enlarged_affineIndependent hc hm)
  rw [hset]
  exact (counter_corral hc (by omega)).1

/-- In the replacing case every legal correction run makes the unique ratio
step, deletes the designated vertex, and accepts its second projection. -/
theorem counter_minor_replace {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m})
    (hν : ν.val ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν.val) :
    (∃ u, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m)
      (Finset.univ \ {some (some ν)}) u 2 ∧
      weightedPoint (enlargedVertices c b m) (Finset.univ \ {some (some ν)}) u = closedPoint c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n →
      B = Finset.univ \ {some (some ν)} ∧ n = 2 ∧
        weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) := by
  have hp := enlarged_affineIndependent hc hm
  have hνB := (Finset.mem_filter.mp hν).2.2
  have hmax' : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val := by
    intro j hj hjB
    have hjq := (Finset.mem_filter.mp hj).2
    have hq := (prefixLength_bounds hm).1
    have hj0 : j ≠ 0 := by intro h; subst j; simp at hjq; omega
    exact hmax j (by simp [zeroBits, hj0, hjB])
  have hcorral : IsCorralAt (maintainedSet (enlargedVertices c b m)
      (Finset.univ \ {some (some ν)})) (closedPoint c b (m + 1)) := by
    rw [survivorSet hc hm ν hν hmax]
    exact (counter_corral hc (by omega)).1
  have htail := minorCorrection_at_corral hp hcorral
    (mixWeights (warmWeights c b m) (projectedWeights c b m) (correctionRatio c b m ν.val))
  have hzneg : projectedWeights c b m (some (some ν)) < 0 := by
    simpa only [projectedWeights, projectedCorralCoefficient, if_neg hνB] using
      projectedZero_neg hc hm ν.property hνB
  constructor
  · obtain ⟨u, hrun, hpoint⟩ := htail.1
    refine ⟨u, MinorCorrection.delete (projectedWeights_projection hc hm)
      ⟨some (some ν), Finset.mem_univ _, hzneg.le⟩ (counter_maximalStep hc hm ν hνB hmax')
      (counter_allowedDeletion hc hm ν hνB) hrun, hpoint⟩
  · intro B u n run
    cases run with
    | accept hz hpos =>
      have heq := projectedWeights_projection_unique hc hm hz
      have h := hpos (some (some ν)) (Finset.mem_univ _)
      rw [heq] at h
      linarith
    | @delete A w z θ D B u n hz _ hstep hdel hnext =>
      have heq := projectedWeights_projection_unique hc hm hz
      subst z
      have hθ := hstep.unique (counter_maximalStep hc hm ν hνB hmax') (fun _ _ => rfl)
      subst θ
      have hD : D = {some (some ν)} := hdel.unique_zero
        (fun i _ => (correction_step_exact hc hm ν hνB hmax').2.2.1 i)
      subst D
      obtain ⟨hB, hn, hpoint⟩ := htail.2 B u n hnext
      exact ⟨hB, by omega, hpoint⟩

/-- A faithful one-major-cycle result: a legal execution exists, and *every*
legal execution under either deletion convention returns the explicit next
corral and point after at most two affine projections. -/
theorem counter_minor_cycle {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∃ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n ∧
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
      weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n →
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
      weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) := by
  have grow (hgrow : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
      (∃ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n ∧
        1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
        weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) ∧
      (∀ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n →
        1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
        weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) := by
    have hset : maintainedSet (enlargedVertices c b m) Finset.univ = corralSet c b (m + 1) := by
      rw [maintainedSet_univ, enlarged_range c hm, corralSet_increment_grow c hgrow]
    have h := counter_minor_grow hc hm hgrow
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
      have h := counter_minor_replace hc hm v hν hmax
      constructor
      · obtain ⟨u, hu, hpoint⟩ := h.1
        exact ⟨Finset.univ \ {some (some v)}, u, 2, hu, by omega, le_rfl,
          survivorSet hc hm v hν hmax, hpoint⟩
      · intro B u n hrun
        obtain ⟨rfl, rfl, hpoint⟩ := h.2 B u n hrun
        exact ⟨by omega, le_rfl, survivorSet hc hm v hν hmax, hpoint⟩
    · exact grow hgrow

/-- Lemma `lem:cpcycle`: the insertion is the linopt answer and is
strictly improving; the current corral weights extended by zero are valid;
and every allowed correction execution has exactly the asserted next state.
The exact one- versus two-projection cases, and the removed index in the latter,
are `counter_minor_grow` and `counter_minor_replace`. -/
theorem counter_major_cycle {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    boxOracle c b (closedPoint c b m) = vertex (widths c b) (entering b m) ∧
    inner ℝ (boxOracle c b (closedPoint c b m)) (closedPoint c b m) < ‖closedPoint c b m‖ ^ 2 ∧
    (∀ i, 0 ≤ warmWeights c b m i) ∧ (∑ i, warmWeights c b m i = 1) ∧
    weightedPoint (enlargedVertices c b m) Finset.univ (warmWeights c b m) = closedPoint c b m ∧
    warmWeights c b m none = 0 ∧
    (∀ i, 0 < warmWeights c b m (some i)) ∧
    (∃ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n ∧
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
      weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) ∧
    (∀ B u n, MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n →
      1 ≤ n ∧ n ≤ 2 ∧ maintainedSet (enlargedVertices c b m) B = corralSet c b (m + 1) ∧
      weightedPoint (enlargedVertices c b m) B u = closedPoint c b (m + 1)) := by
  exact ⟨closedPoint_oracle hc hm, closedPoint_improving hc hm, warmWeights_nonneg hc hm,
    warmWeights_sum c hm, warmWeights_combination hc hm, rfl, activeWeights_pos hc hm,
    counter_minor_cycle hc hm⟩

end
end SPLP.Counter

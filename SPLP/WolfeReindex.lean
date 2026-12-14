/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection

namespace SPLP
noncomputable section

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem weightedPoint_reindex (e : ι ≃ κ) (p : ι → E) (A : Finset ι) (w : ι → ℝ) :
    weightedPoint (p ∘ e.symm) (A.map e.toEmbedding) (w ∘ e.symm) = weightedPoint p A w := by
  simp [weightedPoint, Finset.sum_map]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] [DecidableEq κ] in
theorem maintainedSet_reindex (e : ι ≃ κ) (p : ι → E) (A : Finset ι) :
    maintainedSet (p ∘ e.symm) (A.map e.toEmbedding) = maintainedSet p A := by
  ext v
  constructor
  · rintro ⟨j, hj, hv⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, hi, by simpa using hv⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simp⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem AffineProjectionOn.reindex (e : ι ≃ κ) {p : ι → E} {A : Finset ι} {z : ι → ℝ}
    (h : AffineProjectionOn p A z) :
    AffineProjectionOn (p ∘ e.symm) (A.map e.toEmbedding) (z ∘ e.symm) := by
  constructor
  · simpa [Finset.sum_map] using h.1
  · simpa only [maintainedSet_reindex, weightedPoint_reindex] using h.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem MaximalFeasibleStep.reindex (e : ι ≃ κ) {A : Finset ι} {w z : ι → ℝ} {θ : ℝ}
    (h : MaximalFeasibleStep A w z θ) :
    MaximalFeasibleStep (A.map e.toEmbedding) (w ∘ e.symm) (z ∘ e.symm) θ := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa [mixWeights] using h.2.2.1 i hi
  · intro t ht ht1 hf
    apply h.2.2.2 t ht ht1
    intro i hi
    simpa [mixWeights] using hf (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

omit [DecidableEq ι] [DecidableEq κ] in
theorem AllowedDeletion.reindex (e : ι ≃ κ) {A D : Finset ι} {w : ι → ℝ}
    (h : AllowedDeletion A w D) :
    AllowedDeletion (A.map e.toEmbedding) (w ∘ e.symm) (D.map e.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.1
    exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hiA, hwi⟩ := Finset.mem_filter.mp (h.2.1 hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hiA, rfl⟩, by simpa using hwi⟩
  · rcases h.2.2 with hcard | hD
    · exact Or.inl (by simpa using hcard)
    · right
      rw [hD]
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, ⟨hi, hw⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, by simpa using hw⟩
      · rintro ⟨⟨i, hi, rfl⟩, hw⟩
        exact ⟨i, ⟨hi, by simpa using hw⟩, rfl⟩

/-- Legal correction executions are invariant under arbitrary relabeling of
the maintained vertices; the projection count is unchanged. -/
theorem MinorCorrection.reindex (e : ι ≃ κ) {p : ι → E} {A B : Finset ι}
    {w u : ι → ℝ} {n : ℕ} (run : MinorCorrection p A w B u n) :
    MinorCorrection (p ∘ e.symm) (A.map e.toEmbedding) (w ∘ e.symm)
      (B.map e.toEmbedding) (u ∘ e.symm) n := by
  induction run with
  | accept hz hpos =>
    apply MinorCorrection.accept (hz.reindex e)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa using hpos i hi
  | @delete A w z θ D B u n hz hbad hstep hdel hnext ih =>
    refine MinorCorrection.delete (hz.reindex e) ?_ (hstep.reindex e) (hdel.reindex e) ?_
    · obtain ⟨i, hi, hzi⟩ := hbad
      exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simpa using hzi⟩
    · convert ih using 1 <;> first | rfl | simp only [Finset.map_sdiff]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] [DecidableEq κ] in
/-- Two injective listings of the same finite vertex set differ only by a
bijection of indices, with pointwise equality of the listed vertices. -/
theorem exists_reindex_of_range_eq {p : ι → E} {q : κ → E}
    (hp : Function.Injective p) (hq : Function.Injective q) (hr : Set.range p = Set.range q) :
    ∃ e : ι ≃ κ, ∀ i, q (e i) = p i := by
  let e := (Equiv.ofInjective p hp).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective q hq).symm)
  exact ⟨e, fun _ => Equiv.apply_ofInjective_symm hq _⟩


omit [DecidableEq ι] [DecidableEq κ] in
/-- Barycentric coefficients agree pointwise under the unique relabeling of
an affinely independent finite vertex family. -/
theorem barycentric_reindex_unique [Fintype ι] [Fintype κ] {p : ι → E} {q : κ → E}
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (hr : Set.range p = Set.range q) {w : ι → ℝ} {z : κ → ℝ}
    (hw : ∑ i, w i = 1) (hz : ∑ j, z j = 1)
    (hpoint : (∑ i, w i • p i) = ∑ j, z j • q j) :
    ∃ e : ι ≃ κ, (∀ i, q (e i) = p i) ∧ ∀ i, w i = z (e i) := by
  obtain ⟨e, he⟩ := exists_reindex_of_range_eq hp.injective hq.injective hr
  refine ⟨e, he, ?_⟩
  have hs : (∑ i, z (e i)) = 1 := (e.sum_comp z).trans hz
  have hv : (∑ i, z (e i) • p i) = ∑ j, z j • q j := by
    simp_rw [← he]
    exact e.sum_comp (fun j => z j • q j)
  intro i
  exact hp.eq_of_sum_eq_sum (hw.trans hs.symm) (hpoint.trans hv.symm) i (Finset.mem_univ _)

end
end SPLP

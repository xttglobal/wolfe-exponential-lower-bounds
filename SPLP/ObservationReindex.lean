/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterMinorBitMaxima

namespace SPLP
noncomputable section
variable {d : ℕ} {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem WarmObservation.reindex (e : ι ≃ κ) {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w : ι → ℝ} {x : ℝ} (h : WarmObservation p A w x) :
    WarmObservation (p ∘ e.symm) (A.map e.toEmbedding) (w ∘ e.symm) x := by
  rcases h with ⟨i,hi,hx⟩ | ⟨r,hx⟩
  · exact Or.inl ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,by simpa using hx⟩
  · exact Or.inr ⟨r,by simpa only [weightedPoint_reindex] using hx⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem ProjectionObservation.reindex (e : ι ≃ κ) {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {z : ι → ℝ} {x : ℝ} (h : ProjectionObservation p A z x) :
    ProjectionObservation (p ∘ e.symm) (A.map e.toEmbedding) (z ∘ e.symm) x := by
  rcases h with hw | hn | ⟨i,hi,hx⟩
  · exact Or.inl (hw.reindex e)
  · exact Or.inr (Or.inl (by simpa only [weightedPoint_reindex] using hn))
  · exact Or.inr (Or.inr ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,
      by simpa only [Function.comp_apply, Equiv.symm_apply_apply, weightedPoint_reindex] using hx⟩)

omit [DecidableEq ι] [DecidableEq κ] in
theorem CorrectionObservation.reindex (e : ι ≃ κ) {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w z : ι → ℝ} {θ x : ℝ} (h : CorrectionObservation p A w z θ x) :
    CorrectionObservation (p ∘ e.symm) (A.map e.toEmbedding) (w ∘ e.symm) (z ∘ e.symm) θ x := by
  rcases h with ht | ⟨i,hi,hz,hm,hx⟩ | hw
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,
      by simpa using hz,by simpa using hm,by simpa using hx⟩)
  · exact Or.inr (Or.inr (hw.reindex e))

/-- Relabeling preserves the observed scalar, not only the run's output. -/
theorem MinorObservation.reindex (e : ι ≃ κ) {p : ι → EuclideanSpace ℝ (Fin d)}
    {A B : Finset ι} {w u : ι → ℝ} {n : ℕ} {x : ℝ}
    (h : MinorObservation p A w B u n x) :
    MinorObservation (p ∘ e.symm) (A.map e.toEmbedding) (w ∘ e.symm)
      (B.map e.toEmbedding) (u ∘ e.symm) n x := by
  induction h with
  | warm run hv => exact MinorObservation.warm (run.reindex e) (hv.reindex e)
  | accept hz hpos hv =>
    apply MinorObservation.accept (hz.reindex e) ?_ (hv.reindex e)
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    simpa using hpos i hi
  | delete hz hbad hs hd hn hv =>
    have hn' := hn.reindex e
    rw [Finset.map_sdiff] at hn'
    refine MinorObservation.delete (hz.reindex e) ?_ (hs.reindex e) (hd.reindex e) hn' ?_
    · obtain ⟨i,hi,hz⟩ := hbad
      exact ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,by simpa using hz⟩
    · exact hv.elim (fun h => Or.inl (h.reindex e)) (fun h => Or.inr (h.reindex e))
  | later hz hbad hs hd hn _ ih =>
    have hn' := hn.reindex e
    rw [Finset.map_sdiff] at hn' ih
    refine MinorObservation.later (hz.reindex e) ?_ (hs.reindex e) (hd.reindex e) hn' ih
    obtain ⟨i,hi,hz⟩ := hbad
    exact ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,by simpa using hz⟩

end
end SPLP

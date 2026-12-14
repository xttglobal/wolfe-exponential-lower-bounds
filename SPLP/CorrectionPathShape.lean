/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionPath
import SPLP.WolfeReindex

namespace SPLP.CorrectionPath
variable {κ : Type} [DecidableEq κ]
variable {P : Finset κ → (κ → ℝ) → Prop}
variable {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}

theorem head_support (h : CorrectionPath P A w B u path) : path.head? = some A := by
  cases h <;> rfl

theorem eq_singleton_of_length_one (h : CorrectionPath P A w B u path)
    (hlen : path.length = 1) : path = [A] ∧ B = A := by
  cases h with
  | accept _ _ => exact ⟨rfl, rfl⟩
  | delete _ _ _ _ next => have := next.length_pos; simp_all

theorem eq_pair_of_length_two (h : CorrectionPath P A w B u path)
    (hlen : path.length = 2) : path = [A, B] := by
  cases h with
  | accept _ _ => simp at hlen
  | delete _ _ _ _ next =>
    obtain ⟨hp, hB⟩ := eq_singleton_of_length_one next (by simpa using hlen)
    simp only [hp, hB]

end SPLP.CorrectionPath

namespace SPLP
noncomputable section
variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq ι] [DecidableEq κ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ] in
theorem AllowedDeletion.eq_of_sdiff_eq {A D₀ D₁ : Finset ι} {w₀ w₁ : ι → ℝ}
    (h₀ : AllowedDeletion A w₀ D₀) (h₁ : AllowedDeletion A w₁ D₁)
    (he : A \ D₀ = A \ D₁) : D₀ = D₁ := by
  ext i
  have ha₀ : i ∈ D₀ → i ∈ A := fun hi => (Finset.mem_filter.mp (h₀.2.1 hi)).1
  have ha₁ : i ∈ D₁ → i ∈ A := fun hi => (Finset.mem_filter.mp (h₁.2.1 hi)).1
  have hh := Finset.ext_iff.mp he i
  simp only [Finset.mem_sdiff] at hh
  tauto

theorem CorrectionPath.reindex (e : ι ≃ κ) {p : ι → E} {A B : Finset ι}
    {w u : ι → ℝ} {path : List (Finset ι)}
    (h : CorrectionPath (AffineProjectionOn p) A w B u path) :
    CorrectionPath (AffineProjectionOn (p ∘ e.symm)) (A.map e.toEmbedding) (w ∘ e.symm)
      (B.map e.toEmbedding) (u ∘ e.symm) (path.map (fun C => C.map e.toEmbedding)) := by
  induction h with
  | accept hz hpos =>
    apply CorrectionPath.accept (hz.reindex e)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa using hpos i hi
  | @delete A w z θ D B u path hz hbad hθ hD _ ih =>
    refine CorrectionPath.delete (hz.reindex e) ?_ (hθ.reindex e) (hD.reindex e) ?_
    · obtain ⟨i, hi, hzi⟩ := hbad
      exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simpa using hzi⟩
    · convert ih using 1 <;> first | rfl | simp only [Finset.map_sdiff]

/-- Canonicalization preserves the whole correction path of any actual
listing, and derives the canonical warm coefficients from their barycenter. -/
theorem CorrectionPath.canonicalize [Fintype ι] [Fintype κ]
    {p : ι → E} {q : κ → E} (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (hr : Set.range p = Set.range q) {w : ι → ℝ} {v : κ → ℝ}
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hpoint : weightedPoint p Finset.univ w = weightedPoint q Finset.univ v)
    {B : Finset ι} {u : ι → ℝ} {path : List (Finset ι)}
    (h : CorrectionPath (AffineProjectionOn p) Finset.univ w B u path) :
    ∃ e : ι ≃ κ, (∀ i, q (e i) = p i) ∧
      CorrectionPath (AffineProjectionOn q) Finset.univ v (B.map e.toEmbedding)
        (u ∘ e.symm) (path.map (fun C => C.map e.toEmbedding)) := by
  obtain ⟨e, he⟩ := exists_reindex_of_range_eq hp.injective hq.injective hr
  have hpq : p ∘ e.symm = q := by
    funext j
    simpa using (he (e.symm j)).symm
  have hmap : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := by simp
  have hs : (∑ i, (w ∘ e.symm) i) = 1 := by
    simpa using (e.symm.sum_comp w).trans hw
  have hwp : weightedPoint q Finset.univ (w ∘ e.symm) = weightedPoint q Finset.univ v := by
    have hh := weightedPoint_reindex e p Finset.univ w
    rwa [hpq, hmap, hpoint] at hh
  have hew : w ∘ e.symm = v := by
    funext i
    exact hq.eq_of_sum_eq_sum (hs.trans hv.symm) hwp i (Finset.mem_univ _)
  refine ⟨e, he, ?_⟩
  simpa only [hpq, hmap, hew] using h.reindex e

end
end SPLP

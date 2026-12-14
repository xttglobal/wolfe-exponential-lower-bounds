/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RootSimplexClassification
import SPLP.SimplexBaseConverse

namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

theorem translated_difference (p : EuclideanSpace ℝ α) (w : ℝ) (i j : α) :
    RegularSimplex.translatedVertex p w i - RegularSimplex.translatedVertex p w j =
      w • rootVector i j := by
  ext k
  simp [RegularSimplex.translatedVertex, rootVector] <;> split_ifs <;> ring

theorem translated_gram (p : EuclideanSpace ℝ α) (w : ℝ) {a i j : α}
    (hia : i ≠ a) (hja : j ≠ a) :
    inner ℝ (RegularSimplex.translatedVertex p w i - RegularSimplex.translatedVertex p w a)
      (RegularSimplex.translatedVertex p w j - RegularSimplex.translatedVertex p w a) =
      w ^ 2 * (1 + if i = j then 1 else 0) := by
  rw [translated_difference, translated_difference, real_inner_smul_left, inner_smul_right, inner_root]
  simp only [rootVector]
  by_cases hij : i = j
  · subst j; simp [hia, hia.symm] <;> ring
  · simp [hia, hia.symm, hja, hij, Ne.symm hij] <;> ring

theorem translated_edge_length (p : EuclideanSpace ℝ α) (w : ℝ) {i j : α} (hij : i ≠ j) :
    ‖RegularSimplex.translatedVertex p w i - RegularSimplex.translatedVertex p w j‖ ^ 2 = 2 * w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, translated_gram p w hij hij]
  simp <;> ring

theorem translated_regular (p : EuclideanSpace ℝ α) (w : ℝ) {i j k l : α}
    (hij : i ≠ j) (hkl : k ≠ l) :
    dist (RegularSimplex.translatedVertex p w i) (RegularSimplex.translatedVertex p w j) =
      dist (RegularSimplex.translatedVertex p w k) (RegularSimplex.translatedVertex p w l) := by
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [translated_edge_length p w hij, translated_edge_length p w hkl,
    norm_nonneg (RegularSimplex.translatedVertex p w i - RegularSimplex.translatedVertex p w j),
    norm_nonneg (RegularSimplex.translatedVertex p w k - RegularSimplex.translatedVertex p w l)]

/-- The cycle bound is also stated on the original vertex listing, so the
classification does not change the actual oracle or start. -/
theorem base_simplex_actual_runs {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : κ → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p))
    (r a b : κ) (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α} (ho : IsVertexLinopt p o) (i₀ : κ) :
    (∃ N ≤ Fintype.card κ - 1, Nonempty (WolfeRun o (p i₀) N)) ∧
    ∀ N, WolfePrefix o (p i₀) N → N ≤ Fintype.card κ - 1 := by
  obtain ⟨q, w, φ, hw, hφ, he⟩ := base_simplex_representation hf hp hbase r a b har hbr hab
  let Q := Finset.univ.image φ
  have hcard : Q.card = Fintype.card κ := by simp [Q, Finset.card_image_of_injective _ hφ]
  have hi₀ : φ i₀ ∈ Q := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
  have ho' (y : EuclideanSpace ℝ α) : ∃ e ∈ Q, o y = RegularSimplex.vertex (w⁻¹ • q) w e := by
    obtain ⟨i, hi⟩ := (ho y).1
    refine ⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [he i, RegularSimplex.translated_eq q hw] at hi
    exact hi.symm
  have hstart : RegularSimplex.vertex (w⁻¹ • q) w (φ i₀) = p i₀ := by
    rw [← RegularSimplex.translated_eq q hw]
    exact (he i₀).symm
  have ht := RegularSimplex.termination hw hi₀ ho'
  rw [hcard, hstart] at ht
  refine ⟨ht, ?_⟩
  intro N run
  rw [← hstart] at run
  simpa only [hcard] using RegularSimplex.prefix_bound hw hi₀ ho' run

/-- The converse covers both printed set functions and their literal
base polytopes, with normalization and submodularity proved. -/
theorem simplex_base_converse (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} (hQ : Q.Nonempty) :
    (0 < w → IsSubmodular (positiveSimplexFunction p w Q) ∧
      positiveSimplexFunction p w Q ∅ = 0 ∧
      basePolytope (positiveSimplexFunction p w Q) =
        convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex p w i))) ∧
    (w < 0 → IsSubmodular (negativeSimplexFunction p w Q) ∧
      negativeSimplexFunction p w Q ∅ = 0 ∧
      basePolytope (negativeSimplexFunction p w Q) =
        convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex p w i))) := by
  exact ⟨fun h => ⟨positiveSimplex_submodular p h.le Q, positiveSimplex_empty p w Q,
      positiveSimplex_base p h hQ⟩,
    fun h => ⟨negativeSimplex_submodular p h.le hQ, negativeSimplex_empty p w hQ,
      negativeSimplex_base p h hQ⟩⟩

/-- Complete Proposition simplexbase for an arbitrary d-dimensional
simplex base, with its original input vertices and linopt oracle. -/
theorem simplex_base_complete {d : ℕ} (hd : 2 ≤ d)
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : Fin (d + 1) → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p)) :
    (∃ q : EuclideanSpace ℝ α, ∃ w : ℝ, ∃ Q : Finset α,
      w ≠ 0 ∧ Q.card = d + 1 ∧
      basePolytope f = convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex q w i)) ∧
      (∀ a i j : Q, i ≠ a → j ≠ a →
        inner ℝ (RegularSimplex.translatedVertex q w i - RegularSimplex.translatedVertex q w a)
          (RegularSimplex.translatedVertex q w j - RegularSimplex.translatedVertex q w a) =
          w ^ 2 * (1 + if i = j then 1 else 0)) ∧
      (∀ i j k l : Q, i ≠ j → k ≠ l →
        dist (RegularSimplex.translatedVertex q w i) (RegularSimplex.translatedVertex q w j) =
          dist (RegularSimplex.translatedVertex q w k) (RegularSimplex.translatedVertex q w l))) ∧
    (∀ (o : EuclideanSpace ℝ α → EuclideanSpace ℝ α), IsVertexLinopt p o → ∀ i₀,
      (∃ N ≤ d, Nonempty (WolfeRun o (p i₀) N)) ∧
      ∀ N, WolfePrefix o (p i₀) N → N ≤ d) := by
  constructor
  · obtain ⟨q, w, Q, hw, hcard, hB⟩ := base_simplex_classification hd hf hp hbase
    refine ⟨q, w, Q, hw, hcard, hB, ?_, ?_⟩
    · intro a i j hia hja
      have hi : i.val ≠ a.val := fun h => hia (Subtype.ext h)
      have hj : j.val ≠ a.val := fun h => hja (Subtype.ext h)
      simpa only [Subtype.val_inj] using translated_gram q w hi hj
    · intro i j k l hij hkl
      exact translated_regular q w (fun h => hij (Subtype.ext h)) (fun h => hkl (Subtype.ext h))
  · intro o ho i₀
    let r : Fin (d + 1) := ⟨0, by omega⟩
    let a : Fin (d + 1) := ⟨1, by omega⟩
    let b : Fin (d + 1) := ⟨2, by omega⟩
    have har : a ≠ r := by intro h; have := congrArg Fin.val h; simp [a, r] at this
    have hbr : b ≠ r := by intro h; have := congrArg Fin.val h; simp [b, r] at this
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    simpa using base_simplex_actual_runs hf hp hbase r a b har hbr hab ho i₀

end
end SPLP.Submodular

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCubeOracle

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem exponential_window_signs {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (i : Fin n) :
    (0 ≤ point (prefixWidths c q) (windowWidths c q n) F (Sum.inr i) ↔ F.gamma i ≤ 0) ∧
    (point (prefixWidths c q) (windowWidths c q n) F (Sum.inr i) ≤ 0 ↔ 0 ≤ F.gamma i) := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  have h := exponential_separated hc q n
  have hs : 0 < scale d e F := exponential_scale_pos hc hq n F
  have he : 0 < e i := h.window_pos i
  have hid : e i * point d e F (Sum.inr i) = -scale d e F * F.gamma i := by
    rw [point_window d h.window_ne]
    change e i * (-scale d e F * F.gamma i / e i) = -scale d e F * F.gamma i
    field_simp [he.ne']
  constructor <;> constructor
  · intro hy
    by_contra hg
    have hp := mul_pos hs (lt_of_not_ge hg)
    have hn := mul_nonneg he.le hy
    nlinarith only [hid, hp, hn]
  · intro hg
    by_contra hy
    have hp := mul_neg_of_pos_of_neg he (lt_of_not_ge hy)
    have hn := mul_nonpos_of_nonneg_of_nonpos hs.le hg
    nlinarith only [hid, hp, hn]
  · intro hy
    by_contra hg
    have hp := mul_neg_of_pos_of_neg hs (lt_of_not_ge hg)
    have hn := mul_nonpos_of_nonneg_of_nonpos he.le hy
    nlinarith only [hid, hp, hn]
  · intro hg
    by_contra hy
    have hp := mul_pos he (lt_of_not_ge hy)
    have hn := mul_nonneg hs.le hg
    nlinarith only [hid, hp, hn]

theorem exponential_optimal_support_iff {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (S : Finset (Fin q ⊕ Fin n)) :
    (∀ T, inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) S)
        (point (prefixWidths c q) (windowWidths c q n) F) ≤
      inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) T)
        (point (prefixWidths c q) (windowWidths c q n) F)) ↔
    (∀ i : Fin q, Sum.inl i ∈ S) ∧
    (∀ i : Fin n, Sum.inr i ∈ S → F.gamma i ≤ 0) ∧
    (∀ i : Fin n, Sum.inr i ∉ S → 0 ≤ F.gamma i) := by
  have h := exponential_separated hc q n
  rw [cube_optimal_iff _ (fun i => by cases i with
    | inl i => exact h.prefix_pos i
    | inr i => exact h.window_pos i)]
  constructor
  · rintro ⟨hS, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_contra hi
      have hn := hN (Sum.inl i) hi
      have hp := exponential_prefix_positive hc q n F i
      linarith
    · intro i hi
      exact (exponential_window_signs hc hq n F i).1.mp (hS (Sum.inr i) hi)
    · intro i hi
      exact (exponential_window_signs hc hq n F i).2.mp (hN (Sum.inr i) hi)
  · rintro ⟨hp, hS, hN⟩
    constructor
    · rintro (i | i) hi
      · have := exponential_prefix_positive hc q n F i
        linarith
      · exact (exponential_window_signs hc hq n F i).1.mpr (hS i hi)
    · rintro (i | i) hi
      · exact (hi (hp i)).elim
      · exact (exponential_window_signs hc hq n F i).2.mpr (hN i hi)

/-- Every full-box linopt returns exactly an eligible window insertion, and
all strictly negative gamma coordinates are forced into its support. -/
theorem exponential_oracle_support {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n)}
    (ho : IsVertexLinopt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) o) :
    ∃ W : Finset (Fin n),
      o (point (prefixWidths c q) (windowWidths c q n) F) =
        anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) W ∧
      gammaSum F W ≤ 0 ∧
      (∀ i ∈ W, F.gamma i ≤ 0) ∧ (∀ i, F.gamma i < 0 → i ∈ W) := by
  obtain ⟨S, hS⟩ := (ho (point (prefixWidths c q) (windowWidths c q n) F)).1
  have hh := (ho (point (prefixWidths c q) (windowWidths c q n) F)).2
  rw [← hS] at hh
  obtain ⟨hp, hin, hout⟩ := (exponential_optimal_support_iff hc hq n F S).mp hh
  let W := Finset.univ.filter (fun i : Fin n => Sum.inr i ∈ S)
  have he : enteringSupport W = S := by
    ext i
    rcases i with i | i
    · simp [enteringSupport, hp i]
    · simp [enteringSupport, W]
  have hg (i : Fin n) (hi : i ∈ W) : F.gamma i ≤ 0 := hin i (Finset.mem_filter.mp hi).2
  refine ⟨W, ?_, Finset.sum_nonpos hg, hg, ?_⟩
  · rw [← hS, ← he, cube_entering]
  · intro i hi
    by_contra hn
    have hout' := hout i (by simpa [W] using hn)
    linarith

end
end SPLP.Window

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BaseSimplexEdges

/-! Two independent root directions whose difference is a root share a
same-sign endpoint and have equal magnitudes. Coordinate signs suffice. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

theorem positive_root_coordinate {a b i : α} {t : ℝ} (ht : 0 < t)
    (hi : 0 < (t • rootVector a b) i) : i = a := by
  by_contra h
  simp only [rootVector, PiLp.smul_apply, smul_eq_mul, if_neg h] at hi
  split_ifs at hi <;> linarith

theorem negative_root_coordinate {a b i : α} {t : ℝ} (ht : 0 < t)
    (hi : (t • rootVector a b) i < 0) : i = b := by
  by_contra h
  simp only [rootVector, PiLp.smul_apply, smul_eq_mul, if_neg h] at hi
  split_ifs at hi <;> linarith

theorem root_opposite_values {d : EuclideanSpace ℝ α} {a b i j : α} {t : ℝ}
    (ht : 0 < t) (hd : d = t • rootVector a b) (hi : 0 < d i) (hj : d j < 0) :
    d i = -d j := by
  have hia : i = a := positive_root_coordinate ht (hd ▸ hi)
  have hjb : j = b := negative_root_coordinate ht (hd ▸ hj)
  have hab : a ≠ b := by
    intro h
    have hz : rootVector a b = 0 := by rw [h]; ext k; simp [rootVector]
    rw [hd, hz, smul_zero] at hi
    simp at hi
  subst i; subst j
  simp [hd, rootVector, hab, hab.symm]

theorem root_triangle {i j k l a b : α} {t s r : ℝ}
    (hij : i ≠ j) (hkl : k ≠ l) (ht : 0 < t) (hs : 0 < s) (hr : 0 < r)
    (hnot : ¬∃ q : ℝ, rootVector i j = q • rootVector k l)
    (hd : t • rootVector i j - s • rootVector k l = r • rootVector a b) :
    t = s ∧ ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)) := by
  let d := t • rootVector i j - s • rootVector k l
  have hd' : d = r • rootVector a b := hd
  have hposi (hik : i ≠ k) : 0 < d i := by
    simp only [d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rootVector,
      if_neg hij, if_neg hik]
    split_ifs <;> linarith
  have hposl (hlj : l ≠ j) : 0 < d l := by
    simp only [d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rootVector,
      if_neg hkl.symm, if_neg hlj]
    split_ifs <;> linarith
  have hnegj (hjl : j ≠ l) : d j < 0 := by
    simp only [d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rootVector,
      if_neg hij.symm, if_neg hjl]
    split_ifs <;> linarith
  have hnegk (hki : k ≠ i) : d k < 0 := by
    simp only [d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rootVector,
      if_neg hkl, if_neg hki]
    split_ifs <;> linarith
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := by
      intro h; subst l
      exact hnot ⟨1, by simp⟩
    have he := root_opposite_values hr hd (hposl hjl.symm) (hnegj hjl)
    change d l = -d j at he
    have hl : d l = s := by simp [d, rootVector, hkl.symm, hjl.symm]
    have hj : d j = -t := by simp [d, rootVector, hij.symm, hjl]
    rw [hl, hj] at he
    exact ⟨by linarith, Or.inl ⟨rfl, hjl⟩⟩
  · have hjl : j = l := by
      by_contra h
      have hil : i = l := (positive_root_coordinate hr (hd' ▸ hposi hik)).trans
        (positive_root_coordinate hr (hd' ▸ hposl (Ne.symm h))).symm
      have hjk : j = k := (negative_root_coordinate hr (hd' ▸ hnegj h)).trans
        (negative_root_coordinate hr (hd' ▸ hnegk (Ne.symm hik))).symm
      apply hnot
      refine ⟨-1, ?_⟩
      rw [hil, hjk]
      ext q
      simp [rootVector]
    subst l
    have he := root_opposite_values hr hd (hposi hik) (hnegk (Ne.symm hik))
    change d i = -d k at he
    have hi : d i = t := by simp [d, rootVector, hij, hik]
    have hk : d k = -s := by simp [d, rootVector, hkl, Ne.symm hik]
    rw [hi, hk] at he
    exact ⟨by linarith, Or.inr ⟨rfl, hik⟩⟩

/-- The pairwise alternatives propagate through any reference pair. -/
theorem common_root_endpoint {κ : Type} [Nontrivial κ]
    (A B : κ → α)
    (h : ∀ i j, i ≠ j → (A i = A j ∧ B i ≠ B j) ∨ (B i = B j ∧ A i ≠ A j)) :
    (∃ a, ∀ i, A i = a) ∨ (∃ b, ∀ i, B i = b) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  rcases h i j hij with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · left; refine ⟨A i, ?_⟩
    intro k
    by_cases hki : k = i
    · subst k; rfl
    by_cases hkj : k = j
    · subst k; exact hA.symm
    rcases h k i hki with hk | hk
    · exact hk.1
    rcases h k j hkj with hk' | hk'
    · exact hk'.1.trans hA.symm
    · exact (hB (hk.1.symm.trans hk'.1)).elim
  · right; refine ⟨B i, ?_⟩
    intro k
    by_cases hki : k = i
    · subst k; rfl
    by_cases hkj : k = j
    · subst k; exact hB.symm
    rcases h k i hki with hk | hk
    · rcases h k j hkj with hk' | hk'
      · exact (hA (hk.1.symm.trans hk'.1)).elim
      · exact hk'.1.trans hB.symm
    · exact hk.1

end
end SPLP.Submodular

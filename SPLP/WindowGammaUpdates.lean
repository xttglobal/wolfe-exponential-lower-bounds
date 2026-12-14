/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTransition

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {κ : Type} [Fintype κ] [LinearOrder κ]

theorem Rows.gamma_unique (F : Rows κ) (z : κ → ℝ)
    (hz : ∀ j, ∑ r ∈ F.row j, z r = 1) : z = F.gamma := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr F.unit_det)
  rw [F.gamma_spec]
  funext j
  simpa [Matrix.mulVec, dotProduct, Rows.matrix] using hz j

/-- Rows below an index determine gamma below that index. The proof uses
the first differing coordinate, without computing an inverse. -/
theorem gamma_eq_below (F G : Rows κ) (r : κ) (hrows : ∀ j < r, F.row j = G.row j) :
    ∀ j < r, F.gamma j = G.gamma j := by
  intro j hj
  by_contra hn
  let B := Finset.univ.filter (fun i => i < r ∧ F.gamma i ≠ G.gamma i)
  have hB : B.Nonempty := ⟨j, by simp [B, hj, hn]⟩
  let i := B.min' hB
  have hi := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
  have hlo (a : κ) (ha : a < i) : F.gamma a = G.gamma a := by
    by_contra he
    have haB : a ∈ B := by simp [B, ha.trans hi.1, he]
    exact (not_le_of_gt ha) (Finset.min'_le B a haB)
  have hs : ∑ a ∈ (F.row i).erase i, F.gamma a = ∑ a ∈ (F.row i).erase i, G.gamma a := by
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
    exact hlo a (lt_of_le_of_ne (F.lower i a hm) hne)
  have hF := Finset.sum_erase_add (F.row i) F.gamma (F.diagonal i)
  have hG := Finset.sum_erase_add (F.row i) G.gamma (F.diagonal i)
  have hGrow : ∑ a ∈ F.row i, G.gamma a = 1 := by rw [hrows i hi.1]; exact G.gamma_row i
  rw [F.gamma_row] at hF
  rw [hGrow] at hG
  exact hi.2 (by linarith only [hF, hG, hs])

theorem gamma_replace_below (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (j : κ) (hj : j < ν) :
    (F.replace W ν hν hmax).gamma j = F.gamma j := by
  apply gamma_eq_below (F.replace W ν hν hmax) F ν ?_ j hj
  intro i hi
  simp [Rows.replace, ne_of_lt hi]

theorem gamma_replace_at (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    (F.replace W ν hν hmax).gamma ν = 1 - ∑ j ∈ W.erase ν, F.gamma j := by
  let G := F.replace W ν hν hmax
  have hrow : G.row ν = W := by simp [G, Rows.replace]
  have hg : ∑ j ∈ W, G.gamma j = 1 := by rw [← hrow]; exact G.gamma_row ν
  have hs := Finset.sum_erase_add W G.gamma hν
  have he : ∑ j ∈ W.erase ν, G.gamma j = ∑ j ∈ W.erase ν, F.gamma j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    exact gamma_replace_below F W ν hν hmax j (lt_of_le_of_ne (hmax j hm) hne)
  change G.gamma ν = _
  linarith only [hg, hs, he]

theorem gamma_replace_ge_one (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (hW : ∀ j ∈ W, F.gamma j ≤ 0) :
    1 ≤ (F.replace W ν hν hmax).gamma ν := by
  rw [gamma_replace_at]
  have hs : ∑ j ∈ W.erase ν, F.gamma j ≤ 0 :=
    Finset.sum_nonpos (fun j hj => hW j (Finset.mem_of_mem_erase hj))
  linarith

theorem gamma_at_zero {n : ℕ} (F : Rows (Fin n)) (j : Fin n) (hj : j.val = 0) : F.gamma j = 1 := by
  have hr : F.row j = {j} := by
    apply Finset.Subset.antisymm
    · intro r hr
      have h := F.lower j r hr
      have he : r = j := by apply Fin.ext; omega
      simpa [he]
    · exact Finset.singleton_subset_iff.mpr (F.diagonal j)
  simpa [hr] using F.gamma_row j

theorem gamma_at_one {n : ℕ} (F : Rows (Fin n)) (j : Fin n) (hj : j.val = 1) :
    F.gamma j = 0 ∨ F.gamma j = 1 := by
  let z : Fin n := ⟨0, by omega⟩
  have hz : F.gamma z = 1 := gamma_at_zero F z rfl
  have hne : z ≠ j := by intro he; have := congrArg Fin.val he; dsimp [z] at this; omega
  have hsub : (F.row j).erase j ⊆ {z} := by
    intro r hr
    obtain ⟨hrj, hr⟩ := Finset.mem_erase.mp hr
    have hle := F.lower j r hr
    have he : r = z := by apply Fin.ext; dsimp [z]; have := (Fin.ne_iff_vne r j).mp hrj; omega
    simpa [he]
  have hs := Finset.sum_erase_add (F.row j) F.gamma (F.diagonal j)
  rw [F.gamma_row] at hs
  by_cases hm : z ∈ F.row j
  · have he : (F.row j).erase j = {z} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hm⟩))
    rw [he, Finset.sum_singleton, hz] at hs
    exact Or.inl (by linarith)
  · have he : (F.row j).erase j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have he := Finset.mem_singleton.mp (hsub hr)
      subst r
      exact hm (Finset.mem_of_mem_erase hr)
    rw [he, Finset.sum_empty] at hs
    exact Or.inr (by linarith)

theorem negative_index_ge_two {n : ℕ} (F : Rows (Fin n)) (j : Fin n) (hj : F.gamma j < 0) :
    2 ≤ j.val := by
  by_contra hn
  have he : j.val = 0 ∨ j.val = 1 := by omega
  rcases he with he | he
  · have := gamma_at_zero F j he
    linarith
  · rcases gamma_at_one F j he with h | h <;> linarith

theorem gamma_grow {n : ℕ} (F : Rows (Fin n)) :
    F.grow.gamma = fun i => if i = 0 then 1 else 0 := by
  symm
  apply Rows.gamma_unique
  intro j
  have hz : (0 : Fin (n + 1)) ∈ F.grow.row j := by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  simp [hz]

theorem growth_has_zero {n : ℕ} (F : Rows (Fin (n + 1))) : F.grow.gamma (1 : Fin (n + 2)) = 0 := by
  rw [gamma_grow]
  simp

end
end SPLP.Window

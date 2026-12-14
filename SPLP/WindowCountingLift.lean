/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFixedPhase

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem image_dropSupport {n : ℕ} (W : Finset (Fin (n + 1))) :
    (dropSupport W).image Fin.castSucc = W.erase (Fin.last n) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

def topRefresh {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) : Rows (Fin (n + 1)) :=
  F.replace (fixedSupport F τ) (Fin.last n) ht (fun j _ => Fin.le_last j)

theorem topRefresh_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) : (topRefresh F τ ht).dropLast = F.dropLast :=
  dropLast_replace_top F _ ht _

theorem topRefresh_support {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) :
    fixedSupport (topRefresh F τ ht) τ =
      (fixedSupport F.dropLast (fun i => τ i.castSucc)).image Fin.castSucc := by
  rw [← dropSupport_fixed, image_dropSupport]
  exact fixedSupport_after_top F τ ht _

theorem topRefresh_replay_zero {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) (ν : Fin n)
    (hν : ν.castSucc ∈ fixedSupport (topRefresh F τ ht) τ)
    (hm : ∀ j ∈ fixedSupport (topRefresh F τ ht) τ, j ≤ ν.castSucc) :
    ((topRefresh F τ ht).replace (fixedSupport (topRefresh F τ ht) τ) ν.castSucc hν hm).gamma
      (Fin.last n) = 0 := by
  let J := (topRefresh F τ ht).replace (fixedSupport (topRefresh F τ ht) τ) ν.castSucc hν hm
  have hne : Fin.last n ≠ ν.castSucc := ne_of_gt (Fin.castSucc_lt_last ν)
  have htop : J.row (Fin.last n) = fixedSupport F τ := by simp [J, topRefresh, Rows.replace, hne]
  have hrow : J.row ν.castSucc = (fixedSupport F τ).erase (Fin.last n) := by
    simp only [J, Rows.replace, if_pos rfl]
    exact fixedSupport_after_top F τ ht _
  have ha := J.gamma_row (Fin.last n)
  have hb := J.gamma_row ν.castSucc
  rw [htop] at ha
  rw [hrow] at hb
  have hs := Finset.sum_erase_add (fixedSupport F τ) J.gamma ht
  change J.gamma (Fin.last n) = 0
  linarith only [ha, hb, hs]

/-- Construct the upper phase by inserting one top call before each
lower call. Only the top starts at zero; the lower entry is arbitrary. -/
theorem fixed_phase_lift_counting {n : ℕ} (τ : Fin (n + 1) → Bool)
    (ht : τ (Fin.last n) = true) {A D : Rows (Fin n)} {M : ℕ}
    (h : PolicyPhase (fun G => fixedSupport G (fun i => τ i.castSucc)) A D M)
    (F : Rows (Fin (n + 1))) (he : F.dropLast = A) (hz : F.gamma (Fin.last n) = 0) :
    ∃ E, PolicyPhase (fun G => fixedSupport G τ) F E (2 * M) ∧ E.dropLast = D := by
  induction h generalizing F with
  | done A hA =>
    have htop := counting_top_selected F τ hz ht
    let G := topRefresh F τ htop
    have hg : fixedSupport G τ = ∅ := by
      rw [topRefresh_support, he, hA]
      simp
    have hp := PolicyPhase.step (select := fun R => fixedSupport R τ) F (Fin.last n) htop
      (fun j _ => Fin.le_last j) (PolicyPhase.done (select := fun R => fixedSupport R τ) G hg)
    exact ⟨G, hp, (topRefresh_dropLast F τ htop).trans he⟩
  | @step A ν hν hm D M tail ih =>
    have htop := counting_top_selected F τ hz ht
    let G := topRefresh F τ htop
    have hsup : fixedSupport G τ = (fixedSupport A (fun i => τ i.castSucc)).image Fin.castSucc := by
      rw [topRefresh_support, he]
    have hv : ν.castSucc ∈ fixedSupport G τ := by rw [hsup]; exact Finset.mem_image.mpr ⟨ν, hν, rfl⟩
    have hmax : ∀ j ∈ fixedSupport G τ, j ≤ ν.castSucc := by
      intro j hj
      rw [hsup] at hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hm i hi
    let J := G.replace (fixedSupport G τ) ν.castSucc hv hmax
    have hJ : J.dropLast = A.replace (fixedSupport A (fun i => τ i.castSucc)) ν hν hm := by
      rw [fixed_dropLast_replace_lower]
      apply Rows.ext_rows
      intro i
      have hGA : G.dropLast = A := (topRefresh_dropLast F τ htop).trans he
      by_cases hi : i = ν
      · subst i
        simp only [Rows.replace, if_pos rfl]
        exact congrArg (fun R => fixedSupport R (fun j => τ j.castSucc)) hGA
      · simp only [Rows.replace, if_neg hi]
        exact congrArg (fun R => R.row i) hGA
    have hzero : J.gamma (Fin.last n) = 0 := topRefresh_replay_zero F τ htop ν hv hmax
    obtain ⟨E, hE, hED⟩ := ih J hJ hzero
    have hp := PolicyPhase.step (select := fun R => fixedSupport R τ) F (Fin.last n) htop
      (fun j _ => Fin.le_last j) (PolicyPhase.step G ν.castSucc hv hmax hE)
    refine ⟨E, ?_, hED⟩
    convert hp using 1 <;> omega

theorem phaseLength_counting_top {n : ℕ} (τ : Fin (n + 1) → Bool)
    (F : Rows (Fin (n + 1))) (ht : τ (Fin.last n) = true) (hz : F.gamma (Fin.last n) = 0) :
    phaseLength τ F = 2 * phaseLength (fun i => τ i.castSucc) F.dropLast := by
  obtain ⟨E, hE, _⟩ := fixed_phase_lift_counting τ ht
    (canonical_fixed_phase (fun i => τ i.castSucc) F.dropLast) F rfl hz
  exact hE.eq_canonical.2.symm

end
end SPLP.Window

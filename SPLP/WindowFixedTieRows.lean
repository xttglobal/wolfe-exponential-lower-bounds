/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseProjection

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- A fixed tie word: true chooses the counting (lower) endpoint. -/
def fixedSupport {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => F.gamma i < 0 ∨ (F.gamma i = 0 ∧ τ i = true))

@[simp] theorem mem_fixedSupport {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (i : Fin n) :
    i ∈ fixedSupport F τ ↔ F.gamma i < 0 ∨ (F.gamma i = 0 ∧ τ i = true) := by
  simp [fixedSupport]

theorem fixedSupport_admissible {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) :
    Admissible F (fixedSupport F τ) := by
  constructor
  · intro i hi
    rcases (mem_fixedSupport F τ i).mp hi with hi | ⟨hi, _⟩
    · exact hi.le
    · exact hi.le
  · intro i hi
    exact (mem_fixedSupport F τ i).mpr (Or.inl hi)

theorem dropSupport_fixed {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool) :
    dropSupport (fixedSupport F τ) = fixedSupport F.dropLast (fun i => τ i.castSucc) := by
  ext i
  simp [gamma_dropLast]

/-- A top update cannot be immediately followed by another top update,
even if all tie choices are changed. -/
theorem top_update_not_consecutive {n : ℕ} (F : Rows (Fin (n + 1)))
    (W : Finset (Fin (n + 1))) (ht : Fin.last n ∈ W) (hm : ∀ j ∈ W, j ≤ Fin.last n)
    (hW : Admissible F W) (V : Finset (Fin (n + 1)))
    (hV : Admissible (F.replace W (Fin.last n) ht hm) V) : Fin.last n ∉ V := by
  intro hh
  exact (not_le_of_gt (admissible_replace_positive F W (Fin.last n) ht hm hW))
    (hV.1 (Fin.last n) hh)

/-- With a fixed tie word, a top-only update is followed by exactly the
same selected lower support. This is the deterministic replay identity. -/
theorem fixedSupport_after_top {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ)
    (hm : ∀ j ∈ fixedSupport F τ, j ≤ Fin.last n) :
    fixedSupport (F.replace (fixedSupport F τ) (Fin.last n) ht hm) τ =
      (fixedSupport F τ).erase (Fin.last n) := by
  let G := F.replace (fixedSupport F τ) (Fin.last n) ht hm
  have hp : 0 < G.gamma (Fin.last n) :=
    admissible_replace_positive F _ _ ht hm (fixedSupport_admissible F τ)
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change Fin.last n ∈ fixedSupport G τ ↔ _
    simp only [mem_fixedSupport, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
    exact ⟨fun hh => by rcases hh with hh | ⟨hh, _⟩ <;> linarith, False.elim⟩
  · have he := gamma_replace_below F (fixedSupport F τ) (Fin.last n) ht hm i.castSucc
        (Fin.castSucc_lt_last i)
    simp [he]

/-- The two stored row equations force top gamma back to zero after the
replayed nonempty lower call. This uses the literal rows, not a sign
certificate or an assumed alternating trajectory. -/
theorem top_replay_resets_zero {n : ℕ} (F : Rows (Fin (n + 1)))
    (W : Finset (Fin (n + 1))) (ht : Fin.last n ∈ W) (hm : ∀ j ∈ W, j ≤ Fin.last n)
    (ν : Fin (n + 1)) (hν : ν ∈ W.erase (Fin.last n))
    (hmax : ∀ j ∈ W.erase (Fin.last n), j ≤ ν) :
    ((F.replace W (Fin.last n) ht hm).replace (W.erase (Fin.last n)) ν hν hmax).gamma
      (Fin.last n) = 0 := by
  let J := (F.replace W (Fin.last n) ht hm).replace (W.erase (Fin.last n)) ν hν hmax
  have hne : ν ≠ Fin.last n := (Finset.mem_erase.mp hν).1
  have htop : J.row (Fin.last n) = W := by simp [J, Rows.replace, Ne.symm hne]
  have hrow : J.row ν = W.erase (Fin.last n) := by simp [J, Rows.replace]
  have ha := J.gamma_row (Fin.last n)
  have hb := J.gamma_row ν
  rw [htop] at ha
  rw [hrow] at hb
  have hs := Finset.sum_erase_add W J.gamma ht
  change J.gamma (Fin.last n) = 0
  linarith only [ha, hb, hs]

theorem counting_top_selected {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (hzero : F.gamma (Fin.last n) = 0) (ht : τ (Fin.last n) = true) :
    Fin.last n ∈ fixedSupport F τ := by simp [hzero, ht]

end
end SPLP.Window

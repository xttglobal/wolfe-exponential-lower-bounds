/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDropLast

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- One complete literal row phase. The last call has empty entering
support and grows the window; its cost is one. All earlier calls are the
maximum-index replacements proved by the actual Wolfe classification. -/
inductive Phase {n : ℕ} : Rows (Fin n) → Rows (Fin n) → ℕ → Prop
  | done (F : Rows (Fin n)) (h : Admissible F ∅) : Phase F F 1
  | step (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
      (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (h : Admissible F W)
      {D : Rows (Fin n)} {L : ℕ} (tail : Phase (F.replace W ν hν hmax) D L) : Phase F D (L + 1)

theorem Phase.positive {n : ℕ} {F D : Rows (Fin n)} {L : ℕ} (h : Phase F D L) : 0 < L := by
  cases h <;> omega

/-- Delete calls updating only the top row. The retained calls form an
entire phase of the lower rows. A positive initial top gamma saves one
call in the upper bound because a top update cannot occur first. -/
theorem Phase.dropLast {n : ℕ} {F D : Rows (Fin (n + 1))} {L : ℕ} (h : Phase F D L) :
    ∃ M, Phase F.dropLast D.dropLast M ∧ M ≤ L ∧ L ≤ 2 * M ∧
      (0 < F.gamma (Fin.last n) → L < 2 * M) := by
  induction h with
  | done F h =>
    refine ⟨1, Phase.done _ ?_, by omega, by omega, fun _ => by omega⟩
    simpa [dropSupport] using admissible_dropLast h
  | @step F W ν hν hmax h D L tail ih =>
    obtain ⟨M, hM, hML, hLM, hstrict⟩ := ih
    by_cases he : ν = Fin.last n
    · subst ν
      rw [dropLast_replace_top] at hM
      have hpos := admissible_replace_positive F W (Fin.last n) hν hmax h
      have hlt := hstrict hpos
      refine ⟨M, hM, by omega, by omega, ?_⟩
      intro hp
      have hn := h.1 (Fin.last n) hν
      linarith
    · obtain ⟨μ, rfl⟩ := Fin.eq_castSucc_of_ne_last he
      rw [dropLast_replace_lower] at hM
      have hh := Phase.step F.dropLast (dropSupport W) μ
        (by simpa using hν) (fun j hj => hmax j.castSucc ((mem_dropSupport W j).mp hj))
        (admissible_dropLast h) hM
      exact ⟨M + 1, hh, by omega, by omega, fun _ => by omega⟩

theorem Phase.singleton {F D : Rows (Fin 1)} {L : ℕ} (h : Phase F D L) : L = 1 := by
  cases h with
  | done => rfl
  | step F W ν hν hmax h tail =>
    have hg := gamma_at_zero F ν (by have := ν.isLt; omega)
    have hh := h.1 ν hν
    linarith

/-- The deterministic phase cap from the fresh-tie argument, valid for
every triangular entry and every adaptive resolution of ties. -/
theorem Phase.length_le {n : ℕ} {F D : Rows (Fin (n + 1))} {L : ℕ} (h : Phase F D L) :
    L ≤ 2 ^ n := by
  induction n generalizing L with
  | zero => simpa [h.singleton]
  | succ n ih =>
    obtain ⟨M, hM, _, hLM, _⟩ := h.dropLast
    have hb := ih hM
    rw [pow_succ]
    omega

end
end SPLP.Window

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseTermination

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem PolicyPhase.unique {n : ℕ} {select : Rows (Fin n) → Finset (Fin n)}
    {F D E : Rows (Fin n)} {L M : ℕ} (h : PolicyPhase select F D L)
    (g : PolicyPhase select F E M) : D = E ∧ L = M := by
  induction h generalizing E M with
  | done F he =>
    cases g with
    | done => exact ⟨rfl, rfl⟩
    | step F ν hν hm tail =>
      have hf : False := by simpa [he] using hν
      exact hf.elim
  | step F ν hν hm tail ih =>
    cases g with
    | done F he =>
      have hf : False := by simpa [he] using hν
      exact hf.elim
    | step F μ hμ hm' tail' =>
      have he : ν = μ := le_antisymm (hm' ν hν) (hm μ hμ)
      subst μ
      obtain ⟨hD, hL⟩ := ih tail'
      exact ⟨hD, congrArg (fun a => a + 1) hL⟩

theorem fixed_dropLast_replace_lower {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (ν : Fin n) (hν : ν.castSucc ∈ fixedSupport F τ)
    (hm : ∀ j ∈ fixedSupport F τ, j ≤ ν.castSucc) :
    (F.replace (fixedSupport F τ) ν.castSucc hν hm).dropLast =
      F.dropLast.replace (fixedSupport F.dropLast (fun i => τ i.castSucc)) ν
        (by simpa [← dropSupport_fixed] using hν)
        (fun j hj => hm j.castSucc (by simpa [← dropSupport_fixed] using hj)) := by
  simpa only [dropSupport_fixed] using dropLast_replace_lower F (fixedSupport F τ) ν hν hm

theorem PolicyPhase.fixed_dropLast {n : ℕ} {τ : Fin (n + 1) → Bool}
    {F D : Rows (Fin (n + 1))} {L : ℕ}
    (h : PolicyPhase (fun G => fixedSupport G τ) F D L) :
    ∃ M, PolicyPhase (fun G => fixedSupport G (fun i => τ i.castSucc)) F.dropLast D.dropLast M ∧
      M ≤ L ∧ L ≤ 2 * M ∧ (0 < F.gamma (Fin.last n) → L < 2 * M) := by
  induction h with
  | done F h =>
    have he : fixedSupport F.dropLast (fun i => τ i.castSucc) = ∅ := by
      rw [← dropSupport_fixed, h]
      simp [dropSupport]
    exact ⟨1, PolicyPhase.done _ he, by omega, by omega, fun _ => by omega⟩
  | @step F ν hν hm D L tail ih =>
    obtain ⟨M, hM, hML, hLM, hstrict⟩ := ih
    by_cases he : ν = Fin.last n
    · subst ν
      rw [dropLast_replace_top] at hM
      have hp := admissible_replace_positive F _ (Fin.last n) hν hm (fixedSupport_admissible F τ)
      have hh := hstrict hp
      refine ⟨M, hM, by omega, by omega, ?_⟩
      intro hpos
      have hnon := (fixedSupport_admissible F τ).1 (Fin.last n) hν
      linarith
    · obtain ⟨μ, rfl⟩ := Fin.eq_castSucc_of_ne_last he
      rw [fixed_dropLast_replace_lower] at hM
      have hh := PolicyPhase.step F.dropLast μ
        (by simpa [← dropSupport_fixed] using hν)
        (fun j hj => hm j.castSucc (by simpa [← dropSupport_fixed] using hj)) hM
      exact ⟨M + 1, hh, by omega, by omega, fun _ => by omega⟩

theorem fixed_phase_exists_all {n : ℕ} (τ : Fin n → Bool) (F : Rows (Fin n)) :
    ∃ D L, PolicyPhase (fun G => fixedSupport G τ) F D L := by
  cases n with
  | zero =>
    exact ⟨F, 1, PolicyPhase.done F (by ext i; exact Fin.elim0 i)⟩
  | succ n =>
    obtain ⟨D, L, h, _, _⟩ := fixed_phase_exists τ F
    exact ⟨D, L, h⟩

def phaseEnd {n : ℕ} (τ : Fin n → Bool) (F : Rows (Fin n)) : Rows (Fin n) :=
  Classical.choose (fixed_phase_exists_all τ F)

def phaseLength {n : ℕ} (τ : Fin n → Bool) (F : Rows (Fin n)) : ℕ :=
  Classical.choose (Classical.choose_spec (fixed_phase_exists_all τ F))

theorem canonical_fixed_phase {n : ℕ} (τ : Fin n → Bool) (F : Rows (Fin n)) :
    PolicyPhase (fun G => fixedSupport G τ) F (phaseEnd τ F) (phaseLength τ F) :=
  Classical.choose_spec (Classical.choose_spec (fixed_phase_exists_all τ F))

theorem PolicyPhase.eq_canonical {n : ℕ} {τ : Fin n → Bool} {F D : Rows (Fin n)} {L : ℕ}
    (h : PolicyPhase (fun G => fixedSupport G τ) F D L) :
    D = phaseEnd τ F ∧ L = phaseLength τ F := h.unique (canonical_fixed_phase τ F)

theorem phaseEnd_dropLast {n : ℕ} (τ : Fin (n + 1) → Bool) (F : Rows (Fin (n + 1))) :
    (phaseEnd τ F).dropLast = phaseEnd (fun i => τ i.castSucc) F.dropLast := by
  obtain ⟨M, hM, _⟩ := (canonical_fixed_phase τ F).fixed_dropLast
  exact hM.eq_canonical.1

theorem phaseLength_dropLast_le {n : ℕ} (τ : Fin (n + 1) → Bool) (F : Rows (Fin (n + 1))) :
    phaseLength (fun i => τ i.castSucc) F.dropLast ≤ phaseLength τ F := by
  obtain ⟨M, hM, hML, _⟩ := (canonical_fixed_phase τ F).fixed_dropLast
  rwa [hM.eq_canonical.2] at hML

theorem phaseLength_positive {n : ℕ} (τ : Fin n → Bool) (F : Rows (Fin n)) :
    0 < phaseLength τ F :=
  ((canonical_fixed_phase τ F).toPhase (fun G => fixedSupport_admissible G τ)).positive

end
end SPLP.Window

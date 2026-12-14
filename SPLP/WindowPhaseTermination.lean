/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFixedTieRows

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- An unfinished phase prefix counts replacements only. -/
inductive PhasePrefix {n : ℕ} : Rows (Fin n) → Rows (Fin n) → ℕ → Prop
  | nil (F : Rows (Fin n)) : PhasePrefix F F 0
  | step (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
      (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (h : Admissible F W)
      {D : Rows (Fin n)} {L : ℕ} (tail : PhasePrefix (F.replace W ν hν hmax) D L) :
      PhasePrefix F D (L + 1)

theorem PhasePrefix.dropLast {n : ℕ} {F D : Rows (Fin (n + 1))} {L : ℕ}
    (h : PhasePrefix F D L) :
    ∃ M, PhasePrefix F.dropLast D.dropLast M ∧ M ≤ L ∧ L ≤ 2 * M + 1 ∧
      (0 < F.gamma (Fin.last n) → L ≤ 2 * M) := by
  induction h with
  | nil F => exact ⟨0, PhasePrefix.nil _, by omega, by omega, fun _ => by omega⟩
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
      have hh := PhasePrefix.step F.dropLast (dropSupport W) μ
        (by simpa using hν) (fun j hj => hmax j.castSucc ((mem_dropSupport W j).mp hj))
        (admissible_dropLast h) hM
      exact ⟨M + 1, hh, by omega, by omega, fun _ => by omega⟩

theorem PhasePrefix.singleton {F D : Rows (Fin 1)} {L : ℕ} (h : PhasePrefix F D L) : L = 0 := by
  cases h with
  | nil => rfl
  | step F W ν hν hmax h tail =>
    have hg := gamma_at_zero F ν (by have := ν.isLt; omega)
    have hh := h.1 ν hν
    linarith

/-- No sequence of replacements can use all 2^n calls: a growth call
must occur by then, even if choices depend on the whole past. -/
theorem PhasePrefix.length_lt {n : ℕ} {F D : Rows (Fin (n + 1))} {L : ℕ}
    (h : PhasePrefix F D L) : L < 2 ^ n := by
  induction n generalizing L with
  | zero => simp [h.singleton]
  | succ n ih =>
    obtain ⟨M, hM, _, hLM, _⟩ := h.dropLast
    have hb := ih hM
    rw [pow_succ]
    omega

def RowReplacement {n : ℕ} (F G : Rows (Fin n)) : Prop :=
  ∃ (W : Finset (Fin n)) (ν : Fin n) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν),
    Admissible F W ∧ G = F.replace W ν hν hmax

theorem replacement_sequence_prefix {n : ℕ} (F : ℕ → Rows (Fin n)) (a L : ℕ)
    (h : ∀ t < L, RowReplacement (F (a + t)) (F (a + t + 1))) :
    PhasePrefix (F a) (F (a + L)) L := by
  induction L generalizing a with
  | zero => simpa using PhasePrefix.nil (F a)
  | succ L ih =>
    obtain ⟨W, ν, hν, hm, ha, he⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at hν hm ha he
    have ht : ∀ t < L, RowReplacement (F (a + 1 + t)) (F (a + 1 + t + 1)) := by
      intro t ht
      have hh := h (t + 1) (by omega)
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
    have hi := ih (a + 1) ht
    rw [he] at hi
    have hp := PhasePrefix.step (F a) W ν hν hm ha hi
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp

theorem no_infinite_row_phase {n : ℕ} (F : ℕ → Rows (Fin (n + 1))) :
    ¬ (∀ t, RowReplacement (F t) (F (t + 1))) := by
  intro h
  have hp := replacement_sequence_prefix F 0 (2 ^ n) (by simpa using fun t (_ : t < 2 ^ n) => h t)
  exact (Nat.lt_irrefl _) hp.length_lt

/-- A completed phase respecting one specified support policy. The
terminal row family is retained for the natural-entry recursion. -/
inductive PolicyPhase {n : ℕ} (select : Rows (Fin n) → Finset (Fin n)) :
    Rows (Fin n) → Rows (Fin n) → ℕ → Prop
  | done (F : Rows (Fin n)) (h : select F = ∅) : PolicyPhase select F F 1
  | step (F : Rows (Fin n)) (ν : Fin n) (hν : ν ∈ select F)
      (hmax : ∀ j ∈ select F, j ≤ ν) {D : Rows (Fin n)} {L : ℕ}
      (tail : PolicyPhase select (F.replace (select F) ν hν hmax) D L) :
      PolicyPhase select F D (L + 1)

theorem PolicyPhase.toPhase {n : ℕ} {select : Rows (Fin n) → Finset (Fin n)}
    (ha : ∀ F, Admissible F (select F)) {F D : Rows (Fin n)} {L : ℕ}
    (h : PolicyPhase select F D L) : Phase F D L := by
  induction h with
  | done F h => exact Phase.done F (by simpa [← h] using ha F)
  | step F ν hν hm tail ih => exact Phase.step F _ ν hν hm (ha F) ih

theorem policy_phase_or_prefix {n : ℕ} (select : Rows (Fin n) → Finset (Fin n))
    (ha : ∀ F, Admissible F (select F)) (L : ℕ) (F : Rows (Fin n)) :
    (∃ D M, PolicyPhase select F D M) ∨ ∃ D, PhasePrefix F D L := by
  induction L generalizing F with
  | zero => exact Or.inr ⟨F, PhasePrefix.nil F⟩
  | succ L ih =>
    by_cases he : select F = ∅
    · exact Or.inl ⟨F, 1, PolicyPhase.done F he⟩
    · have hn := Finset.nonempty_iff_ne_empty.mpr he
      let ν := (select F).max' hn
      have hν : ν ∈ select F := Finset.max'_mem _ _
      have hm : ∀ j ∈ select F, j ≤ ν := fun j hj => Finset.le_max' _ j hj
      rcases ih (F.replace (select F) ν hν hm) with ⟨D, M, hM⟩ | ⟨D, hD⟩
      · exact Or.inl ⟨D, M + 1, PolicyPhase.step F ν hν hm hM⟩
      · exact Or.inr ⟨D, PhasePrefix.step F _ ν hν hm (ha F) hD⟩

theorem policy_phase_exists {n : ℕ} (select : Rows (Fin (n + 1)) → Finset (Fin (n + 1)))
    (ha : ∀ F, Admissible F (select F)) (F : Rows (Fin (n + 1))) :
    ∃ D L, PolicyPhase select F D L ∧ 0 < L ∧ L ≤ 2 ^ n := by
  rcases policy_phase_or_prefix select ha (2 ^ n) F with ⟨D, L, hL⟩ | ⟨D, hD⟩
  · have hp := hL.toPhase ha
    exact ⟨D, L, hL, hp.positive, hp.length_le⟩
  · exact ((Nat.lt_irrefl _) hD.length_lt).elim

theorem fixed_phase_exists {n : ℕ} (τ : Fin (n + 1) → Bool) (F : Rows (Fin (n + 1))) :
    ∃ D L, PolicyPhase (fun G => fixedSupport G τ) F D L ∧ 0 < L ∧ L ≤ 2 ^ n :=
  policy_phase_exists _ (fun G => fixedSupport_admissible G τ) F

end
end SPLP.Window

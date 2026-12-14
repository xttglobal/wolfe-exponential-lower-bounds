/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCountingLift

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Natural phase entry: grow the terminal rows of the preceding suffix
phase. The bottom tie bit is retained in the type but never selected. -/
def naturalEntry : {n : ℕ} → (Fin (n + 1) → Bool) → Rows (Fin (n + 1))
  | 0, _ => Rows.empty.grow
  | n + 1, τ => (phaseEnd (fun i => τ i.succ) (naturalEntry (fun i => τ i.succ))).grow

theorem naturalEntry_succ {n : ℕ} (τ : Fin (n + 2) → Bool) :
    naturalEntry τ = (phaseEnd (fun i => τ i.succ) (naturalEntry (fun i => τ i.succ))).grow := rfl

def naturalEnd {n : ℕ} (τ : Fin (n + 1) → Bool) : Rows (Fin (n + 1)) := phaseEnd τ (naturalEntry τ)
def naturalLength {n : ℕ} (τ : Fin (n + 1) → Bool) : ℕ := phaseLength τ (naturalEntry τ)

theorem naturalEntry_dropLast {n : ℕ} (τ : Fin (n + 2) → Bool) :
    (naturalEntry τ).dropLast = naturalEntry (fun i => τ i.castSucc) := by
  induction n with
  | zero =>
    rw [naturalEntry_succ, dropLast_grow]
    have he : (phaseEnd (fun i => τ i.succ) (naturalEntry (fun i => τ i.succ))).dropLast = Rows.empty := by
      apply Rows.ext_rows
      intro i
      exact Fin.elim0 i
    rw [he]
    rfl
  | succ n ih =>
    rw [naturalEntry_succ, dropLast_grow, phaseEnd_dropLast, ih, naturalEntry_succ]
    rfl

theorem naturalEnd_dropLast {n : ℕ} (τ : Fin (n + 2) → Bool) :
    (naturalEnd τ).dropLast = naturalEnd (fun i => τ i.castSucc) := by
  simp only [naturalEnd, phaseEnd_dropLast, naturalEntry_dropLast]

theorem naturalEntry_top_zero {n : ℕ} (τ : Fin (n + 2) → Bool) :
    (naturalEntry τ).gamma (Fin.last (n + 1)) = 0 := by
  have hn : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  rw [naturalEntry_succ, gamma_grow]
  simp [hn]

theorem naturalLength_zero (τ : Fin 1 → Bool) : naturalLength τ = 1 :=
  ((canonical_fixed_phase τ (naturalEntry τ)).toPhase (fun G => fixedSupport_admissible G τ)).singleton

theorem naturalLength_dropLast_le {n : ℕ} (τ : Fin (n + 2) → Bool) :
    naturalLength (fun i => τ i.castSucc) ≤ naturalLength τ := by
  have hh := phaseLength_dropLast_le τ (naturalEntry τ)
  simpa only [naturalEntry_dropLast, naturalLength] using hh

theorem naturalLength_counting {n : ℕ} (τ : Fin (n + 2) → Bool)
    (ht : τ (Fin.last (n + 1)) = true) :
    naturalLength τ = 2 * naturalLength (fun i => τ i.castSucc) := by
  have hh := phaseLength_counting_top τ (naturalEntry τ) ht (naturalEntry_top_zero τ)
  simpa only [naturalEntry_dropLast, naturalLength] using hh

def countingHigher {n : ℕ} (τ : Fin (n + 1) → Bool) : ℕ :=
  ∑ i : Fin n, if τ i.succ = true then 1 else 0

theorem countingHigher_card {n : ℕ} (τ : Fin (n + 1) → Bool) :
    countingHigher τ = (Finset.univ.filter (fun i : Fin n => τ i.succ = true)).card := by
  simp only [countingHigher, Finset.card_filter]

theorem countingHigher_succ {n : ℕ} (τ : Fin (n + 2) → Bool) :
    countingHigher τ = countingHigher (fun i => τ i.castSucc) +
      (if τ (Fin.last (n + 1)) = true then 1 else 0) := by
  unfold countingHigher
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The manuscript's phase inequality f(w)>=2^(#l(w)), derived from
literal phase executions and their natural recursively defined entries. -/
theorem naturalLength_ge_pow {n : ℕ} (τ : Fin (n + 1) → Bool) :
    2 ^ countingHigher τ ≤ naturalLength τ := by
  induction n with
  | zero => simp [countingHigher, naturalLength_zero]
  | succ n ih =>
    have hlo := ih (fun i => τ i.castSucc)
    rw [countingHigher_succ]
    cases hb : τ (Fin.last (n + 1)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hlo.trans (naturalLength_dropLast_le τ)
    | true =>
      simp only [↓reduceIte, pow_succ]
      rw [naturalLength_counting τ hb]
      omega

end
end SPLP.Window

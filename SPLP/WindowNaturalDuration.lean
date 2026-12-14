/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowWordDuration

namespace SPLP.Window
noncomputable section
open scoped Classical

def naturalRows (τ : ℕ → Bool) (q m : ℕ) : Rows (Fin (m + 1)) :=
  naturalEntry (fun i => τ (q + i.val))

def phaseCost (τ : ℕ → Bool) (q m : ℕ) : ℕ :=
  naturalLength (fun i : Fin (m + 1) => τ (q + i.val))

def phaseCounting (τ : ℕ → Bool) (q m : ℕ) : ℕ :=
  countingHigher (fun i : Fin (m + 1) => τ (q + i.val))

theorem naturalRows_grow (τ : ℕ → Bool) (q m : ℕ) :
    (phaseEnd (fun i => τ (q + 1 + i.val)) (naturalRows τ (q + 1) m)).grow =
      naturalRows τ q (m + 1) := by
  simp only [naturalRows, naturalEntry_succ, Fin.val_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Expanding the remaining-duration recursion gives exactly the natural
phase sum; the summation index increases with the window size. -/
theorem remaining_natural_sum (τ : ℕ → Bool) (q m : ℕ) :
    remainingCalls τ q (m + 1) (naturalRows τ q m) =
      ∑ j : Fin q, phaseCost τ (q - j.val) (m + j.val) := by
  induction q generalizing m with
  | zero => simp [remainingCalls]
  | succ q ih =>
    rw [remainingCalls, naturalRows_grow, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero, Fin.val_succ, Nat.add_sub_add_right]
    change phaseCost τ (q + 1) m + _ = phaseCost τ (q + 1) m + _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1 <;> omega

theorem empty_phase_values (τ : Fin 0 → Bool) :
    phaseEnd τ Rows.empty = Rows.empty ∧ phaseLength τ Rows.empty = 1 := by
  have hh := PolicyPhase.done (select := fun G => fixedSupport G τ) Rows.empty
    (show fixedSupport Rows.empty τ = ∅ by ext i; exact Fin.elim0 i)
  have he := hh.eq_canonical
  exact ⟨he.1.symm, he.2.symm⟩

theorem remaining_initial_sum (τ : ℕ → Bool) (k : ℕ) :
    remainingCalls τ (k + 1) 0 Rows.empty =
      1 + ∑ j : Fin k, phaseCost τ (k - j.val) j.val := by
  rw [remainingCalls]
  have he := empty_phase_values (fun i : Fin 0 => τ (k + 1 + i.val))
  rw [he.1, he.2]
  change 1 + remainingCalls τ k 1 (naturalRows τ k 0) = _
  rw [remaining_natural_sum]
  simp only [Nat.zero_add]

theorem phaseCost_ge_pow (τ : ℕ → Bool) (q m : ℕ) :
    2 ^ phaseCounting τ q m ≤ phaseCost τ q m :=
  naturalLength_ge_pow (fun i : Fin (m + 1) => τ (q + i.val))

theorem word_run_natural_sum {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {o : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : IsVertexLinopt (boxVertices c (k + 1)) o) (hw : RespectsWord c (k + 1) τ o)
    {N : ℕ} (run : WolfeRun o (boxVertices c (k + 1) ∅) N) :
    N = 1 + ∑ j : Fin k, phaseCost τ (k - j.val) j.val := by
  rw [word_run_duration hc (k + 1) τ ho hw run, remaining_initial_sum]

/-- The deterministic pointwise inequality in the random-fixed proof,
now for actual completed original-coordinate box executions. -/
theorem word_run_pointwise {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {o : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : IsVertexLinopt (boxVertices c (k + 1)) o) (hw : RespectsWord c (k + 1) τ o)
    {N : ℕ} (run : WolfeRun o (boxVertices c (k + 1) ∅) N) :
    1 + ∑ j : Fin k, 2 ^ phaseCounting τ (k - j.val) j.val ≤ N := by
  rw [word_run_natural_sum hc k τ ho hw run]
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum (fun j _ => phaseCost_ge_pow τ _ _)

theorem fixedTieOracle_pointwise {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {N : ℕ} (run : WolfeRun (fixedTieOracle c (k + 1) τ) (boxVertices c (k + 1) ∅) N) :
    N = 1 + ∑ j : Fin k, phaseCost τ (k - j.val) j.val ∧
      1 + ∑ j : Fin k, 2 ^ phaseCounting τ (k - j.val) j.val ≤ N :=
  ⟨word_run_natural_sum hc k τ (fixedTieOracle_linopt hc (k + 1) τ)
      (fixedTieOracle_respects hc (k + 1) τ) run,
    word_run_pointwise hc k τ (fixedTieOracle_linopt hc (k + 1) τ)
      (fixedTieOracle_respects hc (k + 1) τ) run⟩

end
end SPLP.Window

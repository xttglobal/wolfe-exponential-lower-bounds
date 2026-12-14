/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRun

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite suffix built from actual major cycles whose physical output is
forced. The terminal constructor includes the actual oracle stopping test. -/
inductive ForcedWolfeSuffix (o : E → E) : Set E → E → ℕ → Type
  | terminal {C y} (stop : ‖y‖ ^ 2 ≤ inner ℝ (o y) y) : ForcedWolfeSuffix o C y 0
  | step {C y C' y' N} (n : ℕ) (cycle : WolfeMajorCycle o C y C' y' n)
      (forced : ∀ D z r, WolfeMajorCycle o C y D z r → D = C' ∧ z = y' ∧ r = n)
      (next : ForcedWolfeSuffix o C' y' N) : ForcedWolfeSuffix o C y (N + 1)

namespace ForcedWolfeSuffix
variable {o : E → E} {C : Set E} {y : E} {N : ℕ}

def point : {C : Set E} → {y : E} → {N : ℕ} → ForcedWolfeSuffix o C y N → ℕ → E
  | _, y, _, .terminal _, _ => y
  | _, y, _, .step _ _ _ _, 0 => y
  | _, _, _, .step _ _ _ tail, m + 1 => point tail m

def corral : {C : Set E} → {y : E} → {N : ℕ} → ForcedWolfeSuffix o C y N → ℕ → Set E
  | C, _, _, .terminal _, _ => C
  | C, _, _, .step _ _ _ _, 0 => C
  | _, _, _, .step _ _ _ tail, m + 1 => corral tail m

def minorCount : {C : Set E} → {y : E} → {N : ℕ} → ForcedWolfeSuffix o C y N → ℕ → ℕ
  | _, _, _, .terminal _, _ => 0
  | _, _, _, .step n _ _ _, 0 => n
  | _, _, _, .step _ _ _ tail, m + 1 => minorCount tail m

@[simp] theorem point_zero (s : ForcedWolfeSuffix o C y N) : s.point 0 = y := by cases s <;> rfl
@[simp] theorem corral_zero (s : ForcedWolfeSuffix o C y N) : s.corral 0 = C := by cases s <;> rfl

theorem cycle (s : ForcedWolfeSuffix o C y N) : ∀ m < N,
    WolfeMajorCycle o (s.corral m) (s.point m) (s.corral (m + 1)) (s.point (m + 1))
      (s.minorCount m) := by
  induction s with
  | terminal _ => intro m hm; omega
  | step n hc hf tail ih =>
    intro m hm
    cases m with
    | zero => simpa only [corral, point, minorCount, corral_zero, point_zero] using hc
    | succ m => exact ih m (by omega)

theorem stop (s : ForcedWolfeSuffix o C y N) :
    ‖s.point N‖ ^ 2 ≤ inner ℝ (o (s.point N)) (s.point N) := by
  induction s with
  | terminal h => exact h
  | step _ _ _ _ ih => exact ih

def to_run (s : ForcedWolfeSuffix o C y N) (hC : C = {y}) : WolfeRun o y N where
  point := s.point
  corral := s.corral
  minorCount := s.minorCount
  initial := s.point_zero
  initial_corral := s.corral_zero.trans hC
  step := s.cycle
  terminal := s.stop

/-- Every completed actual run reaching the initial suffix state must have
exactly its remaining duration. No duration assumption is built into a run. -/
theorem remaining_length (s : ForcedWolfeSuffix o C y N) {start : E} {M : ℕ}
    (run : WolfeRun o start M) : ∀ m ≤ M, run.corral m = C → run.point m = y → M = m + N := by
  induction s with
  | terminal hstop =>
    intro m hm hC hy
    by_contra hne
    have hstep := (run.step m (by omega)).1
    rw [hy] at hstep
    exact (not_lt_of_ge hstop hstep).elim
  | @step C y C' y' N n hc hf tail ih =>
    intro m hm hC hy
    have hlt : m < M := by
      by_contra hnot
      have he : m = M := by omega
      have hstop := run.terminal
      have hyM : run.point M = y := (congrArg run.point he).symm.trans hy
      rw [hyM] at hstop
      exact (not_lt_of_ge hstop hc.1).elim
    have hstep := run.step m hlt
    rw [hC, hy] at hstep
    obtain ⟨hC', hy', _⟩ := hf _ _ _ hstep
    have hlen := ih (m + 1) (by omega) hC' hy'
    omega

theorem length (s : ForcedWolfeSuffix o C y N) (hC : C = {y})
    {M : ℕ} (run : WolfeRun o y M) : M = N := by
  simpa using s.remaining_length run 0 (Nat.zero_le _) (run.initial_corral.trans hC.symm) run.initial

end ForcedWolfeSuffix
end
end SPLP

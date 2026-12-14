/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshCallRun
import SPLP.WindowGraphMean

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- A proved finite bound, kept symbolic: no state space is enumerated. -/
def freshRunHorizon (k : ℕ) : ℕ := Fintype.card (StateCode (k + 1))

abbrev RunCoinIndex (k : ℕ) := Fin (freshRunHorizon k) × Fin (k + 1)

def flatWords (k : ℕ) (w : RunCoinIndex k → Bool) (t : ℕ) : Fin (k + 1) → Bool :=
  fun i => if ht : t < freshRunHorizon k then w (⟨t, ht⟩, i) else false

/-- All post-insertion words are taken from the flat independent sample;
the initial word may be arbitrary and has no effect on the cost. -/
def flatSchedule (k : ℕ) (w : RunCoinIndex k → Bool) (first : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => first i
  | t + 1, i => if hi : i < k + 1 then flatWords k w t ⟨i, hi⟩ else false

theorem flatSchedule_restrict (k : ℕ) (w : RunCoinIndex k → Bool) (first : ℕ → Bool) :
    (fun t (i : Fin (k + 1)) => flatSchedule k w first (t + 1) i.val) = flatWords k w := by
  funext t i
  change (if hi : i.val < k + 1 then flatWords k w t ⟨i.val, hi⟩ else false) = flatWords k w t i
  rw [dif_pos i.isLt]

def flatState (k : ℕ) (w : RunCoinIndex k → Bool) : CallState (k + 1) :=
  CallState.follow (CallState.initial k) (flatWords k w) (freshRunHorizon k)

def flatCost (k : ℕ) (w : RunCoinIndex k → Bool) : ℕ := (flatState k w).cost

theorem flatState_fold (k : ℕ) (w : RunCoinIndex k → Bool) :
    flatState k w = (List.ofFn (fun t i => w (t, i))).foldl CallState.step (CallState.initial k) := by
  unfold flatState CallState.follow
  congr 1
  apply congrArg List.ofFn
  funext t i
  simp [flatWords]

/-- Every legal completed run of a word-respecting scheduled linopt has
the iterator's exact cost, including arbitrary internal minor choices. -/
theorem flatCost_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (w : RunCoinIndex k → Bool) (first : ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (flatSchedule k w first t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N) :
    flatCost k w = N ∧ (flatState k w).q = 0 := by
  have hN := scheduled_prefix_bound hc (k + 1) ho run.toWolfeScheduledPrefix
  have h := CallState.follow_terminal hc k (flatSchedule k w first) ho hw run (freshRunHorizon k)
    (by dsimp only [freshRunHorizon]; omega)
  rw [flatSchedule_restrict] at h
  exact h

theorem flatCost_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (w : RunCoinIndex k → Bool) (first : ℕ → Bool) :
    Nonempty (WolfeScheduledRun (fun t => fixedTieOracle c (k + 1) (flatSchedule k w first t))
      (boxVertices c (k + 1) ∅) (flatCost k w)) ∧ (flatState k w).q = 0 := by
  obtain ⟨N, _, ⟨run⟩⟩ := scheduled_termination hc (k + 1)
    (fun t => fixedTieOracle_linopt hc (k + 1) (flatSchedule k w first t))
  have h := flatCost_run_duration hc k w first
    (fun t => fixedTieOracle_linopt hc (k + 1) (flatSchedule k w first t))
    (fun t => fixedTieOracle_respects hc (k + 1) (flatSchedule k w first t)) run
  refine ⟨?_, h.2⟩
  rw [h.1]
  exact ⟨run⟩

theorem flatState_terminal (k : ℕ) (w : RunCoinIndex k → Bool) : (flatState k w).q = 0 :=
  (flatCost_execution (c := 10) (by norm_num) k w (fun _ => false)).2

/-- Exact identification with the flat independent per-call coin law.
The finite continuation invariant replaces a stopping-time library. -/
theorem flatCost_expectation (b : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    FiniteCoins.expectation b (fun w : RunCoinIndex k → Bool => f (flatCost k w)) =
      freshPhasesExpectation b k 0 Rows.empty.grow (fun rest => f (1 + rest)) := by
  calc
    _ = FiniteCoins.expectation b (fun w : RunCoinIndex k → Bool => CallState.value b f (flatState k w)) := by
      apply congrArg (FiniteCoins.expectation b)
      funext w
      exact (CallState.value_terminal b f _ (flatState_terminal k w)).symm
    _ = CallState.value b f (CallState.initial k) := by
      simp only [flatState_fold]
      exact FiniteCoins.expectation_continuation b CallState.step (CallState.value b f)
        (CallState.value_call b f) (freshRunHorizon k) (CallState.initial k)
    _ = _ := rfl

/-- Include an independent word for the initial call as well. -/
abbrev AllRunCoinIndex (k : ℕ) := Fin (freshRunHorizon k + 1) × Fin (k + 1)

def postCoins (k : ℕ) (w : AllRunCoinIndex k → Bool) : RunCoinIndex k → Bool :=
  fun ti => w (ti.1.succ, ti.2)

def firstCoins (k : ℕ) (w : AllRunCoinIndex k → Bool) : ℕ → Bool :=
  fun i => if hi : i < k + 1 then w (0, ⟨i, hi⟩) else false

def freshSchedule (k : ℕ) (w : AllRunCoinIndex k → Bool) : ℕ → ℕ → Bool :=
  flatSchedule k (postCoins k w) (firstCoins k w)

def freshCost (k : ℕ) (w : AllRunCoinIndex k → Bool) : ℕ := flatCost k (postCoins k w)

/-- Every call-coordinate pair in the finite horizon is exactly its
own sampled bit, including the first call. No adaptive reindexing occurs. -/
theorem freshSchedule_bit (k : ℕ) (w : AllRunCoinIndex k → Bool)
    (t : Fin (freshRunHorizon k + 1)) (i : Fin (k + 1)) :
    freshSchedule k w t.val i.val = w (t, i) := by
  refine Fin.cases ?_ (fun j => ?_) t
  · change (if hi : i.val < k + 1 then w (0, ⟨i.val, hi⟩) else false) = w (0, i)
    rw [dif_pos i.isLt]
  · change (if hi : i.val < k + 1 then flatWords k (postCoins k w) j.val ⟨i.val, hi⟩ else false) =
      w (j.succ, i)
    rw [dif_pos i.isLt]
    unfold flatWords
    rw [dif_pos j.isLt]
    rfl

theorem freshCost_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (w : AllRunCoinIndex k → Bool) :
    Nonempty (WolfeScheduledRun (fun t => fixedTieOracle c (k + 1) (freshSchedule k w t))
      (boxVertices c (k + 1) ∅) (freshCost k w)) :=
  (flatCost_execution hc k (postCoins k w) (firstCoins k w)).1

theorem freshCost_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (w : AllRunCoinIndex k → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (freshSchedule k w t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N) : freshCost k w = N :=
  (flatCost_run_duration hc k (postCoins k w) (firstCoins k w) ho hw run).1

theorem freshCost_expectation (b : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    FiniteCoins.expectation b (fun w : AllRunCoinIndex k → Bool => f (freshCost k w)) =
      freshPhasesExpectation b k 0 Rows.empty.grow (fun rest => f (1 + rest)) := by
  change FiniteCoins.expectation b (fun w : Fin (freshRunHorizon k + 1) × Fin (k + 1) → Bool =>
    f (flatCost k (fun ti => w (ti.1.succ, ti.2)))) = _
  rw [FiniteCoins.expectation_headTail]
  simp only [FiniteCoins.headTailWord_succ, FiniteCoins.expectation_const]
  exact flatCost_expectation b k f

/-- The independent graph sum comparison now applies to the literal
fresh scheduled Wolfe cost, for every increasing observable. -/
theorem freshCost_graph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (k : ℕ) (f : ℕ → ℝ) (hf : Monotone f) :
    graphPhasesExpectation b k 0 (fun rest => f (1 + rest)) ≤
      FiniteCoins.expectation b (fun w : AllRunCoinIndex k → Bool => f (freshCost k w)) := by
  rw [freshCost_expectation]
  exact initial_freshPhases_graph_expectation hb hb1 k f hf

/-- Printed cubic polynomial for the literal box run in dimension k+1.
Transport to the matching family is a separate geometric theorem. -/
theorem freshCost_mean_lower {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) :
    (k + 1 : ℕ) + b * (k.choose 2 : ℝ) + b ^ 3 * (k.choose 3 : ℝ) ≤
      FiniteCoins.expectation b (fun w : AllRunCoinIndex k → Bool => (freshCost k w : ℝ)) := by
  rw [freshCost_expectation]
  exact initial_freshPhases_mean_lower hb hb1 k

end
end SPLP.Window.Fresh

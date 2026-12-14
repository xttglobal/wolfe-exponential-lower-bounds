/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshRunLaw
import SPLP.MatchingOrderSymmetry
import SPLP.WolfeScheduledPullback

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- A concrete injective tie order with any prescribed pair orientations.
Interleaving different pairs does not affect the matching oracle. -/
def wordTie (k : ℕ) (τ : ℕ → Bool) : Fin k ⊕ Fin k → ℕ :=
  MatchingRandom.rank (MatchingRandom.pairFlip (fun j : Fin k => τ j.val))

theorem wordTie_injective (k : ℕ) (τ : ℕ → Bool) : Function.Injective (wordTie k τ) :=
  MatchingRandom.rank_injective _

theorem wordTie_word_at (k : ℕ) (τ : ℕ → Bool) (j : Fin k) :
    orderWord (wordTie k τ) j.val = τ j.val := by
  rw [orderWord_at]
  have hj := j.isLt
  have hk : 0 < k := by omega
  cases h : τ j.val <;>
    simp [wordTie, MatchingRandom.rank, MatchingRandom.pairFlip, h, hk]

def wordOracle (c : ℝ) (k : ℕ) (τ : ℕ → Bool) : Space k → Space k :=
  orderOracle c k (wordTie k τ)

theorem wordOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (τ : ℕ → Bool) (y : Space k) :
    wordOracle c k τ y ∈ basePolytope (setFunction c k) ∧
      ∀ z ∈ basePolytope (setFunction c k), inner ℝ (wordOracle c k τ y) y ≤ inner ℝ z y :=
  orderOracle_minimizes hc k _ (wordTie_injective k τ) y

theorem orderOracle_conjugacy_word {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (tie : Fin k ⊕ Fin k → ℕ) (ht : Function.Injective tie) (τ : ℕ → Bool)
    (hτ : ∀ j : Fin k, orderWord tie j.val = τ j.val)
    (x : EuclideanSpace ℝ (Fin k)) :
    orderOracle c k tie (embed k x) = embed k (Window.fixedTieOracle c k τ x) := by
  rw [orderOracle_conjugacy hc k tie ht]
  have h : (fun j : Fin k => orderWord tie j.val) = fun j : Fin k => τ j.val := funext hτ
  simp only [Window.fixedTieOracle, h]

theorem wordOracle_conjugacy {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    (x : EuclideanSpace ℝ (Fin k)) :
    wordOracle c k τ (embed k x) = embed k (Window.fixedTieOracle c k τ x) :=
  orderOracle_conjugacy_word hc k (wordTie k τ) (wordTie_injective k τ) τ (wordTie_word_at k τ) x

def wordPullbackScheduledRun {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (words : ℕ → ℕ → Bool)
    {N : ℕ} (run : WolfeScheduledRun (fun t => wordOracle c k (words t)) (start c k) N) :
    WolfeScheduledRun (fun t => Window.fixedTieOracle c k (words t)) (Window.boxVertices c k ∅) N :=
  (Block.transfer (0 : Fin k → ℝ)).pullbackScheduledRun (coordinates k) (coordinates_embed k)
    (fun t => wordOracle_conjugacy hc k (words t)) run

def freshOracle (c : ℝ) (k : ℕ) (w : Window.Fresh.AllRunCoinIndex k → Bool) :
    ℕ → Space (k + 1) → Space (k + 1) :=
  fun t => wordOracle c (k + 1) (Window.Fresh.freshSchedule k w t)

def freshDuration (k : ℕ) (w : Window.Fresh.AllRunCoinIndex k → Bool) : ℕ :=
  Window.Fresh.freshCost k w

/-- Each tie orientation is its own original independent call-coordinate
bit. The oracle is a sorted marginal-chain greedy oracle on the matching
subset-inequality base polytope. -/
theorem fresh_pair_orientation (k : ℕ) (w : Window.Fresh.AllRunCoinIndex k → Bool)
    (t : Fin (Window.Fresh.freshRunHorizon k + 1)) (j : Fin (k + 1)) :
    orderWord (wordTie (k + 1) (Window.Fresh.freshSchedule k w t.val)) j.val = w (t, j) := by
  rw [wordTie_word_at, Window.Fresh.freshSchedule_bit]

theorem freshOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (w : Window.Fresh.AllRunCoinIndex k → Bool) (t : ℕ) (y : Space (k + 1)) :
    freshOracle c k w t y ∈ basePolytope (setFunction c (k + 1)) ∧
      ∀ z ∈ basePolytope (setFunction c (k + 1)),
        inner ℝ (freshOracle c k w t y) y ≤ inner ℝ z y :=
  wordOracle_minimizes hc (k + 1) _ y

theorem fresh_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (w : Window.Fresh.AllRunCoinIndex k → Bool) :
    Nonempty (WolfeScheduledRun (freshOracle c k w) (start c (k + 1)) (freshDuration k w)) := by
  obtain ⟨run⟩ := Window.Fresh.freshCost_execution hc k w
  exact ⟨(Block.transfer (0 : Fin (k + 1) → ℝ)).mapScheduledRun
    (fun t => wordOracle_conjugacy (by linarith) (k + 1) (Window.Fresh.freshSchedule k w t)) run⟩

/-- Every completed legal matching run has the sampled cost. In
particular no canonical choice of internal minor cycles is assumed. -/
theorem fresh_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (w : Window.Fresh.AllRunCoinIndex k → Bool) {N : ℕ}
    (run : WolfeScheduledRun (freshOracle c k w) (start c (k + 1)) N) :
    N = freshDuration k w := by
  have boxrun := wordPullbackScheduledRun (by linarith) (k + 1) (Window.Fresh.freshSchedule k w) run
  exact (Window.Fresh.freshCost_run_duration hc k w
    (fun t => Window.fixedTieOracle_linopt hc (k + 1) (Window.Fresh.freshSchedule k w t))
    (fun t => Window.fixedTieOracle_respects hc (k + 1) (Window.Fresh.freshSchedule k w t)) boxrun).symm

theorem fresh_graph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ)
    (f : ℕ → ℝ) (hf : Monotone f) :
    Window.Fresh.graphPhasesExpectation b k 0 (fun rest => f (1 + rest)) ≤
      FiniteCoins.expectation b (fun w : Window.Fresh.AllRunCoinIndex k → Bool => f (freshDuration k w)) :=
  Window.Fresh.freshCost_graph_expectation hb hb1 k f hf

/-- Arbitrary interleavings between pairs, even chosen with knowledge
of the sampled execution, give the same cost when the pair orientations
are the prescribed fresh bits. -/
theorem fresh_order_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (w : Window.Fresh.AllRunCoinIndex k → Bool)
    (ties : ℕ → Fin (k + 1) ⊕ Fin (k + 1) → ℕ)
    (ht : ∀ t, Function.Injective (ties t))
    (hτ : ∀ t (j : Fin (k + 1)), orderWord (ties t) j.val = Window.Fresh.freshSchedule k w t j.val)
    {N : ℕ} (run : WolfeScheduledRun (fun t => orderOracle c (k + 1) (ties t)) (start c (k + 1)) N) :
    N = freshDuration k w := by
  let boxrun := (Block.transfer (0 : Fin (k + 1) → ℝ)).pullbackScheduledRun
    (coordinates (k + 1)) (coordinates_embed (k + 1))
    (fun t => orderOracle_conjugacy_word (by linarith) (k + 1) (ties t) (ht t)
      (Window.Fresh.freshSchedule k w t) (hτ t)) run
  exact (Window.Fresh.freshCost_run_duration hc k w
    (fun t => Window.fixedTieOracle_linopt hc (k + 1) (Window.Fresh.freshSchedule k w t))
    (fun t => Window.fixedTieOracle_respects hc (k + 1) (Window.Fresh.freshSchedule k w t)) boxrun).symm

theorem fresh_mean_lower {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) :
    (k + 1 : ℕ) + b * (k.choose 2 : ℝ) + b ^ 3 * (k.choose 3 : ℝ) ≤
      FiniteCoins.expectation b (fun w : Window.Fresh.AllRunCoinIndex k → Bool => (freshDuration k w : ℝ)) :=
  Window.Fresh.freshCost_mean_lower hb hb1 k

end
end SPLP.MatchingWindow

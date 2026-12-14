/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowOrderedTrialComparison
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Ring

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def countedCoordinates {n : ℕ} (ps : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun r => r.val ≠ 0 ∧ firstCountsAt r ps = true)

theorem countedCoordinates_card {n : ℕ} (ps : List (Fin n)) :
    (countedCoordinates ps).card = firstCount ps := by
  simp only [countedCoordinates, Finset.card_filter, firstCount]

/-- Enumerate every counting coordinate in chronological order, which
is decreasing coordinate order. The domain has exactly J lower elements. -/
def countedDescendingEmbedding {n : ℕ} (ps : List (Fin n)) :
    Fin (firstCount ps) ↪o OrderDual (Fin n) :=
  (show Finset (OrderDual (Fin n)) from countedCoordinates ps).orderEmbOfFin (countedCoordinates_card ps)

def countedTrialOrder {n : ℕ} (ps : List (Fin n)) : Fin (firstCount ps) → Fin n :=
  countedDescendingEmbedding ps

theorem countedTrialOrder_strictAnti {n : ℕ} (ps : List (Fin n)) : StrictAnti (countedTrialOrder ps) := by
  intro i j hij
  exact (countedDescendingEmbedding ps).strictMono hij

theorem countedTrialOrder_mem {n : ℕ} (ps : List (Fin n)) (j : Fin (firstCount ps)) :
    (countedTrialOrder ps j).val ≠ 0 ∧ firstCountsAt (countedTrialOrder ps j) ps = true := by
  have hm : countedTrialOrder ps j ∈ countedCoordinates ps :=
    Finset.orderEmbOfFin_mem (α := OrderDual (Fin n))
      (show Finset (OrderDual (Fin n)) from countedCoordinates ps) (countedCoordinates_card ps) j
  exact (Finset.mem_filter.mp hm).2

/-- The lower-first block one-layer binomial inequality on every event of the
whole lower tape and B with a specified completed lower pivot record.
All J counted coordinates are included by the explicit descending enumeration. -/
theorem conditional_lower_record_comparison {depth n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (ps : List (Fin (n + 1)))
    (Q : (List (Fin (n + 1) → Bool) × Bool) → Prop)
    (hrecord : ∀ obs, Q obs → (runTape F.dropLast obs.1).pivots = ps)
    (hfinish : ∀ obs, Q obs → (runTape F.dropLast obs.1).finished = true) (t : ℕ) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ topCountAfterInitial F w < t) ≤
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1)))) *
        FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount ps) → Bool => FiniteCoins.wordCount v < t) := by
  apply ordered_counted_trials_comparison hb hb1 F hF (countedTrialOrder ps)
    (countedTrialOrder_strictAnti ps) (fun j => (countedTrialOrder_mem ps j).1) Q ?_ hfinish
  intro obs ho j
  rw [hrecord obs ho]
  exact (countedTrialOrder_mem ps j).2

/-- The same comparison at every real threshold, as in stochastic
domination; natural ceilings introduce no threshold restriction. -/
theorem conditional_lower_record_comparison_real {depth n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (ps : List (Fin (n + 1)))
    (Q : (List (Fin (n + 1) → Bool) × Bool) → Prop)
    (hrecord : ∀ obs, Q obs → (runTape F.dropLast obs.1).pivots = ps)
    (hfinish : ∀ obs, Q obs → (runTape F.dropLast obs.1).finished = true) (t : ℝ) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ (topCountAfterInitial F w : ℝ) < t) ≤
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1)))) *
        FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount ps) → Bool => (FiniteCoins.wordCount v : ℝ) < t) := by
  simpa only [Nat.lt_ceil] using
    conditional_lower_record_comparison (depth := depth) hb hb1 F hF ps Q hrecord hfinish ⌈t⌉₊

/-- Conditioning on a specified complete lower tape and B gives exactly
the requested Bin(J,b^2) lower-tail bound on every positive-mass fibre. -/
theorem conditional_lower_tape_binomial {depth n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (tape : List (Fin (n + 1) → Bool)) (B : Bool)
    (hfinish : (runTape F.dropLast tape).finished = true)
    (hpos : 0 < FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      lowerDrivingTape w = tape ∧ w (initialTopIndex depth (n + 1)) = B)) (t : ℝ) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      (lowerDrivingTape w = tape ∧ w (initialTopIndex depth (n + 1)) = B) ∧
        (topCountAfterInitial F w : ℝ) < t) /
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        lowerDrivingTape w = tape ∧ w (initialTopIndex depth (n + 1)) = B) ≤
      FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount (runTape F.dropLast tape).pivots) → Bool =>
        (FiniteCoins.wordCount v : ℝ) < t) := by
  have hh := conditional_lower_record_comparison_real (depth := depth) hb hb1 F hF
    (runTape F.dropLast tape).pivots (fun obs => obs.1 = tape ∧ obs.2 = B)
    (fun obs ho => by rw [ho.1]) (fun obs ho => by simpa only [ho.1] using hfinish) t
  apply (div_le_iff₀ hpos).mpr
  simpa only [mul_comm] using hh

end
end SPLP.Window.Fresh

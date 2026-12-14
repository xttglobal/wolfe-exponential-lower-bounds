/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstLowerCounting

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Number of lower calls examined through the first effective call.
On exhausted input it is the input length; completed execution is handled
separately by `FirstLowerVisit`, so exhaustion is not declared a call. -/
def lowerEffectiveLength {n : ℕ} (r : Fin n) : Rows (Fin n) → List (Fin n → Bool) → ℕ
  | _, [] => 0
  | F, τ :: tape =>
      if he : fixedSupport F τ = ∅ then 1
      else if pivot F τ he ≤ r then 1
      else lowerEffectiveLength r (advance F τ he) tape + 1

theorem lowerEffectiveLength_effective {n : ℕ} (r : Fin n) (F : Rows (Fin n))
    (τ : Fin n → Bool) (tape : List (Fin n → Bool))
    (he : ∀ j ∈ fixedSupport F τ, j ≤ r) : lowerEffectiveLength r F (τ :: tape) = 1 := by
  by_cases hl : fixedSupport F τ = ∅
  · rw [lowerEffectiveLength, dif_pos hl]
  · rw [lowerEffectiveLength, dif_neg hl, if_pos (he _ (pivot_mem _ _ hl))]

theorem lowerEffectiveLength_higher {n : ℕ} (r : Fin n) (F : Rows (Fin n))
    (τ : Fin n → Bool) (tape : List (Fin n → Bool))
    (he : fixedSupport F τ ≠ ∅) (hr : r < pivot F τ he) :
    lowerEffectiveLength r F (τ :: tape) = lowerEffectiveLength r (advance F τ he) tape + 1 := by
  rw [lowerEffectiveLength, dif_neg he, if_neg (not_le_of_gt hr)]

theorem lowerEffectiveLength_le {n : ℕ} (r : Fin n) (F : Rows (Fin n))
    (tape : List (Fin n → Bool)) : lowerEffectiveLength r F tape ≤ tape.length := by
  induction tape generalizing F with
  | nil => rfl
  | cons τ tape ih =>
    by_cases he : fixedSupport F τ = ∅
    · rw [lowerEffectiveLength, dif_pos he]
      simp
    · by_cases hr : pivot F τ he ≤ r
      · rw [lowerEffectiveLength, dif_neg he, if_pos hr]
        simp
      · rw [lowerEffectiveLength_higher r F τ tape he (lt_of_not_ge hr)]
        exact Nat.add_le_add_right (ih _) 1

/-- In particular the scan's stopping time does not depend on any of
the first candidate words used for top decisions and refreshed rows. -/
theorem deferredScan_length_lower {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) :
    (deferredScan r F ws).history.length = lowerEffectiveLength r F.dropLast (ws.map lowerWord) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    by_cases he : fixedSupport F.dropLast (lowerWord w) = ∅
    · have hh : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r := by simp [he]
      rw [deferredScan_effective r F w ws hh, List.map_cons,
        lowerEffectiveLength_effective r F.dropLast _ _ hh]
      rfl
    · by_cases hr : pivot F.dropLast (lowerWord w) he ≤ r
      · have hh : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r :=
          fun j hj => (pivot_max _ _ he j hj).trans hr
        rw [deferredScan_effective r F w ws hh, List.map_cons,
          lowerEffectiveLength_effective r F.dropLast _ _ hh]
        rfl
      · rw [deferredScan_higher r F w ws he (lt_of_not_ge hr)]
        change (deferredScan r (blockAdvance F w he) ws).history.length + 1 = _
        rw [List.map_cons, lowerEffectiveLength_higher r F.dropLast _ _ he (lt_of_not_ge hr),
          ih, blockAdvance_dropLast]

theorem FirstLowerVisit.lower_length {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    lowerEffectiveLength r F.dropLast (ws.map lowerWord) = pre.length + 1 := by
  rw [← deferredScan_length_lower]
  exact h.scan.2

theorem lowerDrivingTape_first_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool)
    (t : Fin (depth + 1)) (j : Fin (n + 1)) :
    lowerDrivingTape (FiniteCoins.flipAt w (t, false, j)) = lowerDrivingTape w := by
  unfold lowerDrivingTape
  congr 1
  funext i k
  apply FiniteCoins.flipAt_other
  intro he
  have hh := congrArg (fun p : BlockCoinIndex depth n => p.2.1) he
  change true = false at hh
  cases hh

theorem firstLowerIndex_bound {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) :
    lowerEffectiveLength r F.dropLast (lowerDrivingTape w) - 1 < depth + 1 := by
  have hh := lowerEffectiveLength_le r F.dropLast (lowerDrivingTape w)
  have hlen : (lowerDrivingTape w).length = depth + 1 := List.length_ofFn
  rw [hlen] at hh
  omega

/-- The first-effective lower block index on completed executions.
On an exhausted tape this is only a bounded index, not a claimed visit. -/
def firstLowerIndex {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Fin (depth + 1) :=
  ⟨lowerEffectiveLength r F.dropLast (lowerDrivingTape w) - 1, firstLowerIndex_bound F r w⟩

theorem FirstLowerVisit.flat_index {depth n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {sample : BlockCoinIndex depth n → Bool}
    {pre rest : List (BlockIndex n → Bool)} {w : BlockIndex n → Bool}
    (h : FirstLowerVisit r F (blockWords sample) H w rest pre) :
    (firstLowerIndex F r sample).val = pre.length := by
  have hmap : (blockWords sample).map lowerWord = lowerDrivingTape sample :=
    map_blockWords_lowerDrivingTape sample
  have hh := h.lower_length
  rw [hmap] at hh
  change lowerEffectiveLength r F.dropLast (lowerDrivingTape sample) - 1 = pre.length
  rw [hh]
  omega

theorem firstLowerIndex_first_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1)) :
    firstLowerIndex F r (FiniteCoins.flipAt w (t, false, j)) = firstLowerIndex F r w := by
  apply Fin.ext
  change lowerEffectiveLength r F.dropLast (lowerDrivingTape _) - 1 =
    lowerEffectiveLength r F.dropLast (lowerDrivingTape w) - 1
  rw [lowerDrivingTape_first_flip]

/-- At the proved lower horizon cap, a counted coin occurs at this
lower-tape-determined index in the actual upper block execution. -/
theorem flat_counting_visit {depth n : ℕ} (F : Rows (Fin (n + 2))) (r : Fin (n + 1))
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (sample : BlockCoinIndex depth (n + 1) → Bool)
    (hcap : 2 ^ n ≤ depth + 1)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape sample)).pivots = true) :
    ∃ H w rest pre, FirstLowerVisit r F (blockWords sample) H w rest pre ∧
      (firstLowerIndex F r sample).val = pre.length ∧ lowerWord w r = true := by
  have hmap : (blockWords sample).map lowerWord = lowerDrivingTape sample :=
    map_blockWords_lowerDrivingTape sample
  have hf : (runTape F.dropLast ((blockWords sample).map lowerWord)).finished = true := by
    rw [hmap]
    apply runTape_finishes
    simpa only [lowerDrivingTape, List.length_ofFn] using hcap
  obtain ⟨H, w, rest, pre, hv⟩ := firstLowerVisit_exists r F (blockWords sample) hf
  refine ⟨H, w, rest, pre, hv, hv.flat_index, (hv.counted_iff hF hr).mp ?_⟩
  rwa [hmap]

end
end SPLP.Window.Fresh

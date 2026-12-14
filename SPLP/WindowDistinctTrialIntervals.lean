/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowIntervalTrialEvents

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Two different counting first-effective coordinates have disjoint
charged intervals. The endpoint comparison is proved from the lower interpreter. -/
theorem countedIntervals_disjoint {n : ℕ} (F : Rows (Fin n))
    (tape : List (Fin n → Bool)) (r s : Fin n) (hne : r ≠ s)
    (hr : firstCountsAt r (runTape F tape).pivots = true)
    (hs : firstCountsAt s (runTape F tape).pivots = true) (i : ℕ)
    (hra : lowerEffectiveLength r F tape ≤ i) (hre : i < lowerTrialEnd r F tape)
    (hsa : lowerEffectiveLength s F tape ≤ i) (hse : i < lowerTrialEnd s F tape) : False := by
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · have hh := lowerTrialEnd_before_next s r hrs F tape hs
    omega
  · have hh := lowerTrialEnd_before_next r s hsr F tape hr
    omega

def successfulIntervalTrials {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun r => r.val ≠ 0 ∧
    firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true ∧ intervalTrialUpdate F r w)

/-- Actual top-update times after the initial block, explicitly excluding
any padded calls after growth. -/
def laterTopUpdateTimes {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : Finset (Fin (depth + 1)) :=
  Finset.univ.filter (fun t => t.val ≠ 0 ∧
    (runBlocks lowerFirstBlock F ((blockWords w).take t.val)).finished = false ∧
    TopSelected (runBlocks lowerFirstBlock F ((blockWords w).take t.val)).terminal (fun p => w (t, p)))

/-- Every successful trial can be charged injectively to a real top
update. Its time is positive, so the initial update B is not charged. -/
theorem successfulIntervalTrials_card_le {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) :
    (successfulIntervalTrials F w).card ≤ (laterTopUpdateTimes F w).card := by
  have hex (r : {r // r ∈ successfulIntervalTrials F w}) :
      ∃ t : {t // t ∈ laterTopUpdateTimes F w},
        trialCut F r.val w ≤ t.val.val ∧ t.val.val < lowerTrialEnd r.val F.dropLast (lowerDrivingTape w) := by
    have hr := (Finset.mem_filter.mp r.property).2
    obtain ⟨i, ha, he, hu, hi, ht⟩ := hr.2.2
    have hb : i < depth + 1 := by simpa only [blockWords, List.length_ofFn] using hi
    let t : Fin (depth + 1) := ⟨i, hb⟩
    have hm : t ∈ laterTopUpdateTimes F w := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, hu, ?_⟩
      · have hp := trialCut_pos F r.val w
        change i ≠ 0
        omega
      · simpa only [blockWords, List.getElem_ofFn] using ht
    exact ⟨⟨t, hm⟩, ha, he⟩
  choose pick hp using hex
  apply Finset.card_le_card_of_injective (f := pick)
  intro r s heq
  apply Subtype.ext
  by_contra hne
  have hr := (Finset.mem_filter.mp r.property).2.2.1
  have hs := (Finset.mem_filter.mp s.property).2.2.1
  have hh := hp r
  rw [heq] at hh
  exact countedIntervals_disjoint F.dropLast (lowerDrivingTape w) r.val s.val hne hr hs
    (pick s).val.val hh.1 hh.2 (hp s).1 (hp s).2

end
end SPLP.Window.Fresh

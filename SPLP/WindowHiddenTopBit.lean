/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowExposurePath

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Only membership of r in the top row may differ. -/
structure TopBitEquivalent {n : ℕ} (F G : Rows (Fin (n + 1))) (r : Fin n) : Prop where
  lower : ∀ j : Fin n, F.row j.castSucc = G.row j.castSucc
  top : (F.row (Fin.last n)).erase r.castSucc = (G.row (Fin.last n)).erase r.castSucc

theorem sum_erase_zero {κ : Type} [DecidableEq κ] (S : Finset κ) (f : κ → ℝ)
    (r : κ) (hr : f r = 0) : ∑ j ∈ S.erase r, f j = ∑ j ∈ S, f j := by
  by_cases hm : r ∈ S
  · simpa only [hr, add_zero] using Finset.sum_erase_add S f hm
  · rw [Finset.erase_eq_of_notMem hm]

/-- An unexamined row bit at a zero-gamma coordinate cannot affect any
gamma, hence cannot affect the next oracle support or pivot decision. -/
theorem TopBitEquivalent.gamma_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) : F.gamma = G.gamma := by
  apply Rows.gamma_unique G F.gamma
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [← sum_erase_zero _ F.gamma r.castSucc hz, ← h.top,
      sum_erase_zero _ F.gamma r.castSucc hz]
    exact F.gamma_row (Fin.last n)
  · rw [← h.lower i]
    exact F.gamma_row i.castSucc

theorem TopBitEquivalent.support_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) (τ : Fin (n + 1) → Bool) :
    fixedSupport F τ = fixedSupport G τ := by
  ext j
  simp only [mem_fixedSupport, h.gamma_eq hz]

theorem TopBitEquivalent.admissible {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) (W : Finset (Fin (n + 1))) :
    Admissible F W ↔ Admissible G W := by
  simp only [Admissible, h.gamma_eq hz]

/-- Replaying the same replacement preserves the hidden-bit relation;
a top replacement discards the old bit altogether. -/
theorem TopBitEquivalent.replace {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (W : Finset (Fin (n + 1))) (ν : Fin (n + 1))
    (hν : ν ∈ W) (hm : ∀ j ∈ W, j ≤ ν) :
    TopBitEquivalent (F.replace W ν hν hm) (G.replace W ν hν hm) r := by
  constructor
  · intro j
    by_cases hj : j.castSucc = ν <;> simp [Rows.replace, hj, h.lower j]
  · by_cases ht : Fin.last n = ν <;> simp [Rows.replace, ht, h.top]

/-- Changing just the fresh coin at r gives two stored rows related by
the hidden-bit relation. This supplies concrete variants for later replay. -/
theorem refreshed_top_equivalent {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (τ υ : Fin (n + 1) → Bool) (hword : ∀ j, j ≠ r.castSucc → τ j = υ j)
    (ht : Fin.last n ∈ fixedSupport F τ) (hu : Fin.last n ∈ fixedSupport F υ)
    (hm : ∀ j ∈ fixedSupport F τ, j ≤ Fin.last n)
    (hn : ∀ j ∈ fixedSupport F υ, j ≤ Fin.last n) :
    TopBitEquivalent (F.replace (fixedSupport F τ) (Fin.last n) ht hm)
      (F.replace (fixedSupport F υ) (Fin.last n) hu hn) r := by
  constructor
  · intro j
    simp [Rows.replace]
  · simp only [Rows.replace, ite_true]
    ext j
    by_cases hj : j = r.castSucc
    · simp [hj]
    · simp only [Finset.mem_erase, mem_fixedSupport, hword j hj]

/-- The entire prefix before r becomes effective can be replayed with
the hidden top-row bit changed, with identical pivots and endpoint gamma. -/
theorem AbovePath.replay_hidden_bit {n : ℕ} {r : Fin n} {F D : Rows (Fin (n + 1))}
    (path : AbovePath r.castSucc F D) {G : Rows (Fin (n + 1))}
    (hFG : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) :
    ∃ E, AbovePath r.castSucc G E ∧ TopBitEquivalent D E r ∧ D.gamma = E.gamma := by
  induction path generalizing G with
  | nil F => exact ⟨G, AbovePath.nil _, hFG, hFG.gamma_eq hz⟩
  | @step F H D ν hr hs tail ih =>
    obtain ⟨W, hν, hm, ha, rfl⟩ := hs
    have hG : Admissible G W := (hFG.admissible hz W).mp ha
    have hrel := hFG.replace W ν hν hm
    have hzero : (F.replace W ν hν hm).gamma r.castSucc = 0 := by
      rw [gamma_replace_below F W ν hν hm r.castSucc hr, hz]
    obtain ⟨E, hp, he, hg⟩ := ih hrel hzero
    exact ⟨E, AbovePath.step ν hr ⟨W, hν, hm, hG, rfl⟩ hp, he, hg⟩

end
end SPLP.Window

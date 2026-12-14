/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinCoordinateLaw
import SPLP.FiniteSelectedBernoulli
import SPLP.FiniteCoinLowerMarginal

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

/-- Exactly the ordered source/target pairs in the printed graph. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def splitEdge {n : ℕ} (e : Edge (n + 1)) : Sum (Edge n) (Fin n) :=
  if ht : e.val.2 = Fin.last n then
    .inr ⟨e.val.1.val, by have hh := e.property; rw [ht] at hh; exact hh⟩
  else
    let hj : e.val.2.val < n := by
      have hi := e.val.2.isLt
      have hn : e.val.2.val ≠ n := fun h => ht (Fin.ext h)
      omega
    .inl ⟨(⟨e.val.1.val, lt_trans e.property hj⟩, ⟨e.val.2.val, hj⟩), e.property⟩

def joinEdge {n : ℕ} : Sum (Edge n) (Fin n) → Edge (n + 1)
  | .inl e => ⟨(e.val.1.castSucc, e.val.2.castSucc), e.property⟩
  | .inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩

def edgeEquiv (n : ℕ) : Edge (n + 1) ≃ Sum (Edge n) (Fin n) where
  toFun := splitEdge
  invFun := joinEdge
  left_inv e := by
    by_cases ht : e.val.2 = Fin.last n
    · apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        simp [splitEdge, joinEdge, ht]
      · simpa [splitEdge, joinEdge, ht] using ht.symm
    · apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> simp [splitEdge, joinEdge, ht]
  right_inv e := by
    cases e with
    | inl e => simp [joinEdge, splitEdge, Fin.castSucc_ne_last]
    | inr i => simp [joinEdge, splitEdge]

def extendEdges {n : ℕ} (old : Edge n → Bool) (incoming : Fin n → Bool) : Edge (n + 1) → Bool :=
  fun e => Sum.elim old incoming (edgeEquiv n e)

theorem extendEdges_old {n : ℕ} (old : Edge n → Bool) (incoming : Fin n → Bool) (e : Edge n) :
    extendEdges old incoming (joinEdge (.inl e)) = old e := by
  change Sum.elim old incoming (edgeEquiv n ((edgeEquiv n).symm (.inl e))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem extendEdges_incoming {n : ℕ} (old : Edge n → Bool) (incoming : Fin n → Bool) (i : Fin n) :
    extendEdges old incoming (joinEdge (.inr i)) = incoming i := by
  change Sum.elim old incoming (edgeEquiv n ((edgeEquiv n).symm (.inr i))) = _
  rw [Equiv.apply_symm_apply]
  rfl

def selectedEdges {n : ℕ} (sources : Fin n → Bool) (edges : Edge n → Bool) : ℕ :=
  ∑ e, (sources e.val.1).toNat * (edges e).toNat

def graphStatistics {n : ℕ} (sources : Fin n → Bool) (edges : Edge n → Bool) : ℕ × ℕ :=
  (1 + FiniteCoins.wordCount sources + selectedEdges sources edges, FiniteCoins.wordCount sources)

theorem selectedEdges_extend {n : ℕ} (sources : Fin n → Bool) (B : Unit → Bool)
    (old : Edge n → Bool) (incoming : Fin n → Bool) :
    selectedEdges (FiniteCoins.extendLastWord sources B) (extendEdges old incoming) =
      selectedEdges sources old + FiniteCoins.selectedCount sources incoming := by
  unfold selectedEdges
  rw [← (edgeEquiv n).symm.sum_comp]
  change (∑ e : Sum (Edge n) (Fin n),
    (FiniteCoins.extendLastWord sources B (joinEdge e).val.1).toNat *
      (extendEdges old incoming (joinEdge e)).toNat) = _
  rw [Fintype.sum_sum_type]
  simp only [extendEdges_old, extendEdges_incoming]
  simp only [joinEdge, FiniteCoins.extendLastWord, Fin.lastCases_castSucc]
  rfl

theorem graphStatistics_extend {n : ℕ} (sources : Fin n → Bool) (B : Unit → Bool)
    (old : Edge n → Bool) (incoming : Fin n → Bool) :
    graphStatistics (FiniteCoins.extendLastWord sources B) (extendEdges old incoming) =
      ((graphStatistics sources old).1 + (B ()).toNat + FiniteCoins.selectedCount sources incoming,
       (graphStatistics sources old).2 + (B ()).toNat) := by
  have hs : FiniteCoins.wordCount (FiniteCoins.extendLastWord sources B) =
      FiniteCoins.wordCount sources + (B ()).toNat := by
    simp only [FiniteCoins.wordCount, Fin.sum_univ_castSucc, FiniteCoins.extendLastWord,
      Fin.lastCases_castSucc, Fin.lastCases_last]
  simp only [graphStatistics, selectedEdges_extend, hs]
  congr 1 <;> omega

theorem expectation_edges_extend (p : ℝ) (n : ℕ) (f : (Edge (n + 1) → Bool) → ℝ) :
    FiniteCoins.expectation p f =
      FiniteCoins.expectation p (fun old : Edge n → Bool =>
        FiniteCoins.expectation p (fun incoming : Fin n → Bool => f (extendEdges old incoming))) := by
  rw [FiniteCoins.expectation_coordinate_equiv p (edgeEquiv n), FiniteCoins.expectation_sum_coordinates]
  rfl

end
end SPLP.Window.GraphComparison

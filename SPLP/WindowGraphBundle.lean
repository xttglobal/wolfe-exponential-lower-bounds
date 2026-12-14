/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphDegree

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

/-- Disjoint phase indices, aligned with the existing phase recursion. -/
def BlockIndex (I : ℕ → Type) : ℕ → ℕ → Type
  | 0, _ => Empty
  | q + 1, n => Sum (I n) (BlockIndex I q (n + 1))

instance blockFintype (I : ℕ → Type) [∀ n, Fintype (I n)] :
    (q n : ℕ) → Fintype (BlockIndex I q n)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | q + 1, n => by
      letI := blockFintype I q (n + 1)
      exact inferInstanceAs (Fintype (Sum (I n) (BlockIndex I q (n + 1))))

abbrev Sources := BlockIndex Fin
abbrev Edges := BlockIndex Edge

def edgeSource : (q n : ℕ) → Edges q n → Sources q n
  | 0, _, e => e.elim
  | _ + 1, _, .inl e => .inl e.val.1
  | q + 1, n, .inr e => .inr (edgeSource q (n + 1) e)

def sourceDegree : (q n : ℕ) → Sources q n → ℕ
  | 0, _, i => i.elim
  | _ + 1, n, .inl i => n - 1 - i.val
  | q + 1, n, .inr i => sourceDegree q (n + 1) i

theorem sourceDegree_le (q n : ℕ) (i : Sources q n) :
    sourceDegree q n i ≤ n + q - 2 := by
  induction q generalizing n with
  | zero => exact i.elim
  | succ q ih =>
    cases i with
    | inl i =>
      change n - 1 - i.val ≤ n + (q + 1) - 2
      have hi := i.isLt
      omega
    | inr i =>
      change sourceDegree q (n + 1) i ≤ _
      have hh := ih (n + 1) i
      omega

theorem potential_degree (q n : ℕ) (B : Sources q n → Bool) :
    FiniteCoins.potentialEdgeCount (edgeSource q n) B =
      ∑ i, sourceDegree q n i * (B i).toNat := by
  induction q generalizing n with
  | zero => simp [FiniteCoins.potentialEdgeCount, Sources, Edges, BlockIndex]
  | succ q ih =>
    change (∑ e : Sum (Edge n) (Edges q (n + 1)),
      (B (edgeSource (q + 1) n e)).toNat) =
        ∑ i : Sum (Fin n) (Sources q (n + 1)), sourceDegree (q + 1) n i * (B i).toNat
    simp only [Fintype.sum_sum_type, edgeSource, sourceDegree]
    rw [phase_potential_degree n (fun i => B (.inl i))]
    congr 1
    exact ih (n + 1) (fun i => B (.inr i))

theorem potential_degree_real (q n : ℕ) (B : Sources q n → Bool) :
    (FiniteCoins.potentialEdgeCount (edgeSource q n) B : ℝ) =
      FiniteCoins.weightedCoinSum (fun i => (sourceDegree q n i : ℝ)) B := by
  rw [potential_degree]
  simp only [Nat.cast_sum, Nat.cast_mul, FiniteCoins.weightedCoinSum]

theorem sourceDegree_total (q n : ℕ) :
    (∑ i : Sources q n, sourceDegree q n i) + n.choose 3 = (n + q).choose 3 := by
  induction q generalizing n with
  | zero => simp [Sources, BlockIndex]
  | succ q ih =>
    change (∑ i : Sum (Fin n) (Sources q (n + 1)), sourceDegree (q + 1) n i) + _ = _
    simp only [Fintype.sum_sum_type, sourceDegree, phase_degree_total]
    have hh := ih (n + 1)
    have hc : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    rw [hc] at hh
    have hn : n + 1 + q = n + (q + 1) := by omega
    rw [hn] at hh
    omega

theorem initial_sourceDegree_total (q : ℕ) :
    (∑ i : Sources q 0, sourceDegree q 0 i) = q.choose 3 := by
  simpa using sourceDegree_total q 0

def bundleLength (q n : ℕ) (B : Sources q n → Bool) (C : Edges q n → Bool) : ℕ :=
  q + (∑ i, (B i).toNat) + FiniteCoins.selectedEdgeCount (edgeSource q n) B C

theorem bundleLength_succ (q n : ℕ) (B : Fin n → Bool) (Bs : Sources q (n + 1) → Bool)
    (C : Edge n → Bool) (Cs : Edges q (n + 1) → Bool) :
    bundleLength (q + 1) n (Sum.elim B Bs) (Sum.elim C Cs) =
      (graphStatistics B C).1 + bundleLength q (n + 1) Bs Cs := by
  simp only [bundleLength, FiniteCoins.selectedEdgeCount,
    graphStatistics, FiniteCoins.wordCount, selectedEdges]
  change (q + 1) + (∑ i : Sum (Fin n) (Sources q (n + 1)), (Sum.elim B Bs i).toNat) +
    (∑ e : Sum (Edge n) (Edges q (n + 1)),
      (Sum.elim B Bs (edgeSource (q + 1) n e)).toNat * (Sum.elim C Cs e).toNat) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [edgeSource, Sum.elim_inl, Sum.elim_inr]
  omega

theorem bundleLength_edges_le (q n : ℕ) (B : Sources q n → Bool) (C : Edges q n → Bool) :
    q + FiniteCoins.selectedEdgeCount (edgeSource q n) B C ≤ bundleLength q n B C := by
  unfold bundleLength
  omega

end
end SPLP.Window.GraphComparison

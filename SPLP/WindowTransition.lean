/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLiteralSupports

namespace SPLP.Window
noncomputable section
open scoped Classical

def UniqueInsertionRatio (c : ℝ) (q n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n) : Prop :=
  let w := insertionWarmWeights (prefixWidths c q) (windowWidths c q n) F
  let z := insertionProjectedWeights (prefixWidths c q) (windowWidths c q n) F W
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ MaximalFeasibleStep Finset.univ w z θ ∧
    (∀ i, mixWeights w z θ i = 0 ↔ i = some (some ν)) ∧
    (∀ θ', MaximalFeasibleStep Finset.univ w z θ' → θ' = θ) ∧
    (∀ D, AllowedDeletion Finset.univ (mixWeights w z θ) D → D = {some (some ν)})

theorem unique_insertion_ratio {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hW : gammaSum F W ≤ 0) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    UniqueInsertionRatio c q n F W ν := by
  have h := exponential_insertion_step hc hq n F W ν hW hν hmax
  refine ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_⟩
  · intro θ' hh
    exact hh.unique h.2.2.1 (fun _ _ => rfl)
  · intro D hD
    exact hD.unique_zero (fun i _ => h.2.2.2 i)

/-- All printed transition clauses in one predicate in the original box
coordinates. Local row indices are transported by fixedCoordinates. -/
def IsWindowTransition (c : ℝ) (k : ℕ)
    (o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (C : Set (EuclideanSpace ℝ (Fin k))) (y : EuclideanSpace ℝ (Fin k))
    (C' : Set (EuclideanSpace ℝ (Fin k))) (y' : EuclideanSpace ℝ (Fin k)) (m : ℕ) : Prop :=
  ∃ (q n : ℕ) (hk : q + n = k) (F : Rows (Fin n)),
    C = fixedCoordinates q n k hk '' Set.range (vertices (prefixWidths c q) (windowWidths c q n) F) ∧
    y = fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F) ∧
    0 < q ∧ ∃ W X : Finset (Fin n), X ⊆ zeroSupport F ∧ W = negativeSupport F ∪ X ∧
      o y = boxVertices c k (fullSupport q n k hk W) ∧
      ((W = ∅ ∧ m = 1 ∧ ∃ (r : ℕ) (hr : q = r + 1) (hk' : r + (n + 1) = k),
          C' = fixedCoordinates r (n + 1) k hk' ''
            Set.range (vertices (prefixWidths c r) (windowWidths c r (n + 1)) F.grow) ∧
          y' = fixedCoordinates r (n + 1) k hk'
            (point (prefixWidths c r) (windowWidths c r (n + 1)) F.grow)) ∨
       ∃ (ν : Fin n) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν),
         m = 2 ∧ UniqueInsertionRatio c q n F W ν ∧
         C' = fixedCoordinates q n k hk ''
           Set.range (vertices (prefixWidths c q) (windowWidths c q n) (F.replace W ν hν hmax)) ∧
         y' = fixedCoordinates q n k hk
           (point (prefixWidths c q) (windowWidths c q n) (F.replace W ν hν hmax)))

theorem actual_window_transition {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o)
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hs : IsWindowState c k C y) (run : WolfeMajorCycle o C y C' y' m) :
    IsWindowTransition c k o C y C' y' m := by
  obtain ⟨q, n, hk, F, rfl, rfl⟩ := hs
  obtain ⟨D, z, hrun, hD, hz⟩ := fixed_major_pullback q n k hk o _ _ run
  have hq : 0 < q := by
    by_contra hn
    exact (not_le_of_gt run.1)
      ((fixed_window_stopping_iff hc q n k hk F ho).mpr (show q = 0 by omega))
  obtain ⟨W, henter, hW, hin, hneg, hcases⟩ :=
    exponential_major_classification hc hq n F (fixed_oracle_linopt c q n k hk o ho)
  obtain ⟨X, hX, hWX⟩ := (tie_support_iff F W).mp ⟨hin, hneg⟩
  refine ⟨q, n, hk, F, rfl, rfl, hq, W, X, hX, hWX, ?_, ?_⟩
  · have he := congrArg (fixedCoordinates q n k hk) henter
    rw [pullbackOracle, (fixedCoordinates q n k hk).apply_symm_apply, fixed_entering_vertex] at he
    exact he
  · rcases hcases with ⟨hzero, hgrow⟩ | ⟨ν, hν, hmax, hreplace⟩
    · obtain ⟨hm, hset, hpoint⟩ := (hgrow D z m).mp hrun
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
      have hk' : r + (n + 1) = k := by omega
      refine Or.inl ⟨hzero, hm, r, rfl, hk', ?_, ?_⟩
      · rw [hD, hset]
        exact fixed_growth_family c r n k hk hk' F
      · rw [hz, hpoint]
        exact exponential_growth_fixed_point hc r n k hk hk' F
    · obtain ⟨hm, hset, hpoint⟩ := (hreplace D z m).mp hrun
      exact Or.inr ⟨ν, hν, hmax, hm, unique_insertion_ratio hc hq n F W ν hW hν hmax,
        by rw [hD, hset], by rw [hz, hpoint]⟩

end
end SPLP.Window

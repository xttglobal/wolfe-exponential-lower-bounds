/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingValues

namespace SPLP.Matching
noncomputable section
open Encoding Counter

/-- Full matching base-polytope lower bound. The defining function is the
literal direct sum, the input-value bit estimate is strict, and both the
input and all exact-run scalar data have explicit polynomial bounds. -/
theorem matching_lower_bound {c : ℕ} (hc : 3 ≤ c) (b : ℕ) :
    setFunction (c : ℝ) b = Block.setFunction 1 (fun j : Fin (b + 1) => (c : ℝ) ^ (j.val + 1)) 0 ∧
    (∀ S T, setFunction (c : ℝ) b (S ∪ T) + setFunction (c : ℝ) b (S ∩ T) ≤
      setFunction (c : ℝ) b S + setFunction (c : ℝ) b T) ∧
    setFunction (c : ℝ) b ∅ = 0 ∧ setFunction (c : ℝ) b Finset.univ = 0 ∧
    (∀ S, ∃ a : ℕ, setFunction (c : ℝ) b S = a ∧
      a ≤ ∑ j : Fin (b + 1), c ^ (j.val + 1) ∧ a < 2 * c ^ (b + 1) ∧
      (unsignedBits a : ℝ) < (b + 1 : ℕ) * Real.logb 2 c + 2) ∧
    (∑ j : Fin (b + 1), unsignedBits (c ^ (j.val + 1))) ≤ (c.log2 + 1) * (b + 1) ^ 2 + (b + 1) ∧
    (∀ S, setFunction (c : ℝ) b ∅ ≤ setFunction (c : ℝ) b S) ∧
    (0 : Space b) ∈ basePolytope (setFunction (c : ℝ) b) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖(0 : Space b)‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖x‖ ≤ ‖(0 : Space b)‖ → x = 0) ∧
    ∀ tie, Function.Injective tie → (∀ j, tie (Sum.inr j) < tie (Sum.inl j)) →
      (∀ y, orderOracle (c : ℝ) b tie y ∈ basePolytope (setFunction (c : ℝ) b) ∧
        ∀ z ∈ basePolytope (setFunction (c : ℝ) b), inner ℝ (orderOracle (c : ℝ) b tie y) y ≤ inner ℝ z y) ∧
      pointMap b (vertex (widths (c : ℝ) b) ∅) ∈ (basePolytope (setFunction (c : ℝ) b)).extremePoints ℝ ∧
      Nonempty (WolfeRun (orderOracle (c : ℝ) b tie) (pointMap b (vertex (widths (c : ℝ) b) ∅)) (2 ^ b)) ∧
      ∀ N (run : WolfeRun (orderOracle (c : ℝ) b tie) (pointMap b (vertex (widths (c : ℝ) b) ∅)) N),
        N = 2 ^ b ∧ run.point N = 0 ∧ RunBinaryEncoded run (6400 * (c.log2 + 1) * (b + 1) ^ 2 + 3) ∧
        (∀ x, RunScalar run x → ∃ q : ℚ, (q : ℝ) = x ∧
          (rationalBits q : ℝ) ≤ 12803 * (b + 1 : ℕ) ^ 2 * Real.logb 2 c) := by
  obtain ⟨hsub, he, hu, hval, hbits, hmin, hzero, hnmin, huniq⟩ := family_properties hc b
  refine ⟨rfl, hsub, he, hu, hval, hbits, hmin, hzero, hnmin, huniq, ?_⟩
  intro tie hinj htie
  have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact hcR b tie hinj htie
  refine ⟨orderOracle_minimizes hc0 b tie hinj htie, vertex_extreme hc0 b ∅, hex, ?_⟩
  intro N run
  have h := hall N run
  have hb := run_binary_encoding hc b tie hinj htie run
  exact ⟨h.1, h.2.2.2, hb, by simpa using hb.real_encoding (by omega) (by omega)⟩

end
end SPLP.Matching

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.InputEncoding
import SPLP.GraphVertexEncoding
import SPLP.MatchingTheorem
import SPLP.StarTheorem

namespace SPLP
noncomputable section
open Encoding Counter

namespace Matching

theorem run_binary_encoding {c : ℕ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j))
    {N : ℕ} (run : WolfeRun (orderOracle (c : ℝ) b tie) (pointMap b (vertex (widths (c : ℝ) b) ∅)) N) :
    RunBinaryEncoded run (6400 * (c.log2 + 1) * (b + 1) ^ 2 + 3) := by
  have hshort := ((orderBased_wolfe_exact (c := (c : ℝ)) (by exact_mod_cast hc) b tie hinj htie).2 N run).2.2.1
  have h := run.binary_encoding (c := c) (H := c ^ (b + 1)) (by omega) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (one_le_pow₀ (by omega : 1 ≤ c)) (vertex_height_le_dimension (by omega) b)
    (vertex_integer_bound (by omega) b ∅)
    (by
      intro y
      rw [orderOracle_eq (c : ℝ) b tie hinj htie]
      exact vertex_integer_bound (by omega) b _)
    (fun m hm => (hshort m hm).2)
  have he : 1600 * (c.log2 + 1) * Fintype.card (Fin (b + 1) ⊕ Fin (b + 1)) ^ 2 + 3 =
      6400 * (c.log2 + 1) * (b + 1) ^ 2 + 3 := by simp only [Fintype.card_sum, Fintype.card_fin]; ring
  simpa only [he] using h

end Matching

namespace Star

theorem run_binary_encoding {c : ℕ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j))
    {N : ℕ} (run : WolfeRun (orderOracle (c : ℝ) b tie) (greedyVertex (setFunction (c : ℝ) b) rank) N) :
    RunBinaryEncoded run (1600 * (c.log2 + 1) * (b + 2) ^ 2 + 3) := by
  have hshort := ((star_counter (c := (c : ℝ)) (by exact_mod_cast hc) b tie rank hinj htie hrank hfirst).2.2.2 N run).2.2.2.1
  have h := run.binary_encoding (c := c) (H := 2 * c ^ (b + 1)) (by omega) (by simp)
    (by have hh := one_le_pow₀ (by omega : 1 ≤ c) (n := b + 1); omega)
    (vertex_height_le_dimension (by omega) b)
    (by rw [greedy_start (c : ℝ) b rank hrank hfirst]; exact vertex_integer_bound (by omega) b ∅)
    (by
      intro y
      rw [orderOracle_eq (c : ℝ) b tie hinj htie]
      exact vertex_integer_bound (by omega) b _)
    (fun m hm => (hshort m hm).2)
  simpa only [Fintype.card_option, Fintype.card_fin, Nat.add_assoc] using h

/-- Full star lower-bound theorem, including the input function, every
permitted greedy oracle and start, and the uniform exact-run bit bound.
Here the printed ground-set size is n = b + 2; the theorem also covers n=2. -/
theorem star_lower_bound {c : ℕ} (hc : 3 ≤ c) (b : ℕ) :
    (∀ S T, setFunction (c : ℝ) b (S ∪ T) + setFunction (c : ℝ) b (S ∩ T) ≤
      setFunction (c : ℝ) b S + setFunction (c : ℝ) b T) ∧
    setFunction (c : ℝ) b ∅ = 0 ∧ setFunction (c : ℝ) b Finset.univ = 0 ∧
    (∀ S, ∃ a : ℕ, setFunction (c : ℝ) b S = a ∧ a < 2 * c ^ (b + 1)) ∧
    (∀ S, setFunction (c : ℝ) b ∅ ≤ setFunction (c : ℝ) b S) ∧
    (0 : Space (Fin (b + 1))) ∈ basePolytope (setFunction (c : ℝ) b) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖(0 : Space (Fin (b + 1)))‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖x‖ ≤ ‖(0 : Space (Fin (b + 1)))‖ → x = 0) ∧
    ∀ tie rank, Function.Injective tie → (∀ j, tie (some j) < tie none) →
      Function.Injective rank → (∀ j, rank none < rank (some j)) →
      greedyVertex (setFunction (c : ℝ) b) rank ∈ (basePolytope (setFunction (c : ℝ) b)).extremePoints ℝ ∧
      (∀ y, orderOracle (c : ℝ) b tie y ∈ basePolytope (setFunction (c : ℝ) b) ∧
        ∀ z ∈ basePolytope (setFunction (c : ℝ) b), inner ℝ (orderOracle (c : ℝ) b tie y) y ≤ inner ℝ z y) ∧
      Nonempty (WolfeRun (orderOracle (c : ℝ) b tie) (greedyVertex (setFunction (c : ℝ) b) rank) (2 ^ b)) ∧
      ∀ N (run : WolfeRun (orderOracle (c : ℝ) b tie) (greedyVertex (setFunction (c : ℝ) b) rank) N),
        N = 2 ^ b ∧ run.point N = 0 ∧
        RunBinaryEncoded run (1600 * (c.log2 + 1) * (b + 2) ^ 2 + 3) ∧
        (∀ x, RunScalar run x → ∃ q : ℚ, (q : ℝ) = x ∧
          (rationalBits q : ℝ) ≤ 3203 * (b + 2 : ℕ) ^ 2 * Real.logb 2 c) := by
  have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hmin := minimumNorm_unique hc0 b
  refine ⟨setFunction_submodular hc0 b, setFunction_empty _ _, setFunction_univ _ _, ?_, ?_,
    hmin.1, hmin.2.1, hmin.2.2, ?_⟩
  · intro S
    obtain ⟨a, ha⟩ := setFunction_integral c b S
    refine ⟨a, ha, ?_⟩
    have hh := (setFunction_value_bound hcR b S).2
    rw [ha] at hh
    exact_mod_cast hh
  · intro S
    simpa only [setFunction_empty] using setFunction_nonneg hc0 b S
  · intro tie rank hinj htie hrank hfirst
    have h := star_counter hcR b tie rank hinj htie hrank hfirst
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro N run
    have hh := h.2.2.2 N run
    have he := run_binary_encoding hc b tie rank hinj htie hrank hfirst run
    exact ⟨hh.1, hh.2.2.2.2, he, by
      simpa using he.real_encoding (by omega) (by omega)⟩

end Star
end
end SPLP

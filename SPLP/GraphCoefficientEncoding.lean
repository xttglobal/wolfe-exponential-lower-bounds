/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RunCoefficientEncoding
import SPLP.GraphRunEncoding

namespace SPLP
open Encoding Counter
noncomputable section

theorem Star.run_scalar_with_coefficients_encoding {c : ℕ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j))
    {N : ℕ} (run : WolfeRun (Star.orderOracle (c : ℝ) b tie)
      (greedyVertex (Star.setFunction (c : ℝ) b) rank) N)
    {x : ℝ} (hx : RunScalarWithCoefficients run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧
      (rationalBits q : ℝ) ≤ 3203 * (b + 2 : ℕ)^2 * Real.logb 2 c := by
  have hshort := ((Star.star_counter (c := (c : ℝ)) (by exact_mod_cast hc) b
    tie rank hinj htie hrank hfirst).2.2.2 N run).2.2.2.1
  have h := run.scalar_with_coefficients_encoding (c := c) (H := 2 * c^(b+1))
    (by omega) (by simp)
    (by have hh := one_le_pow₀ (by omega : 1 ≤ c) (n := b+1); omega)
    (Star.vertex_height_le_dimension (by omega) b)
    (by rw [Star.greedy_start (c : ℝ) b rank hrank hfirst]
        exact Star.vertex_integer_bound (by omega) b ∅)
    (by intro y; rw [Star.orderOracle_eq (c : ℝ) b tie hinj htie]
        exact Star.vertex_integer_bound (by omega) b _)
    (fun m hm => (hshort m hm).2) hx
  obtain ⟨q, hq, hb⟩ := h
  refine ⟨q, hq, ?_⟩
  have hb' : rationalBits q ≤ 1600 * (c.log2+1) * (b+2)^2+3 := by
    simpa only [Fintype.card_option, Fintype.card_fin, Nat.add_assoc] using hb
  simpa using rationalBits_real_bound (by omega : 2 ≤ c) (by omega : 1 ≤ b+2) q hb'

theorem Matching.run_scalar_with_coefficients_encoding {c : ℕ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j))
    {N : ℕ} (run : WolfeRun (Matching.orderOracle (c : ℝ) b tie)
      (Matching.pointMap b (vertex (widths (c : ℝ) b) ∅)) N)
    {x : ℝ} (hx : RunScalarWithCoefficients run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧
      (rationalBits q : ℝ) ≤ 12803 * (b + 1 : ℕ)^2 * Real.logb 2 c := by
  have hshort := ((Matching.orderBased_wolfe_exact (c := (c : ℝ))
    (by exact_mod_cast hc) b tie hinj htie).2 N run).2.2.1
  have h := run.scalar_with_coefficients_encoding (c := c) (H := c^(b+1))
    (by omega) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (one_le_pow₀ (by omega : 1 ≤ c)) (Matching.vertex_height_le_dimension (by omega) b)
    (Matching.vertex_integer_bound (by omega) b ∅)
    (by intro y; rw [Matching.orderOracle_eq (c : ℝ) b tie hinj htie]
        exact Matching.vertex_integer_bound (by omega) b _)
    (fun m hm => (hshort m hm).2) hx
  obtain ⟨q, hq, hb⟩ := h
  have he : 1600 * (c.log2+1) * Fintype.card (Fin (b+1) ⊕ Fin (b+1))^2+3 =
      6400 * (c.log2+1) * (b+1)^2+3 := by simp only [Fintype.card_sum, Fintype.card_fin]; ring
  rw [he] at hb
  refine ⟨q, hq, ?_⟩
  simpa using rationalBits_real_bound (by omega : 2 ≤ c) (by omega : 1 ≤ b+1) q hb

end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialObservationRun
import SPLP.CounterObservationEncoding
import SPLP.CounterWholeRunBitMaxima

namespace SPLP.Counter
open Encoding
noncomputable section

/-- An explicit fixed polynomial in d,H,B. For the printed application,
d=k, m=n=k+1, H=c^k, and B=n!*(m*H^2)^n. -/
def observationPolynomial (d H B : ℕ) : ℕ :=
  observationScalarPolynomial d (observationStagePolynomial d H ((d+1)*H*B))

def counterObservationHeight (c k : ℕ) : ℕ :=
  observationPolynomial k (c^k) (minorBound (k+1) (k+1) (c^k))

theorem observation_polynomial_encoding {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {x : ℝ} (hx : RunObservation run x) : FractionBound x (counterObservationHeight c (b+1)) := by
  have hs := ((wolfe_box_exact (c := (c : ℝ)) (by exact_mod_cast hc) b).2 N run).2.2.1
  exact run.observation_polynomial_encoding (by omega)
    (one_le_pow₀ (by omega : 1 ≤ c)) (vertex_integer_bound (by omega) b ∅)
    (fun _ => vertex_integer_bound (by omega) b _) (fun m hm => (hs m hm).2) hx

theorem observation_reduced_components {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {x : ℝ} (hx : RunObservation run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs ≤ counterObservationHeight c (b+1) ∧
      q.den ≤ counterObservationHeight c (b+1) :=
  (observation_polynomial_encoding hc run hx).reduced

theorem observed_component_bits_polynomial {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {L : ℕ} (hL : L ∈ runObservedBitLengths run) :
    L ≤ (counterObservationHeight c (b+1)).log2+1 := by
  obtain ⟨x,hx,q,hq,hbits⟩ := hL
  obtain ⟨q',hq',hb⟩ := RatioCertificate.componentBits_of_fractionBound
    (observation_polynomial_encoding hc run hx) Nat.lt_log2_self
  have heq : q = q' := by exact_mod_cast hq.trans hq'.symm
  simpa only [← heq,hbits] using hb

/-- The measured maxima lie inside the general fixed-polynomial bound.
The argument uses actual attaining runs, without evaluating huge integers. -/
theorem experimental_maxima_within_polynomial :
    105 ≤ (counterObservationHeight 3 8).log2+1 ∧
    241 ≤ (counterObservationHeight 3 12).log2+1 := by
  obtain ⟨⟨run8,h8⟩,⟨run12,h12⟩⟩ := counter_experimental_bit_maxima
  exact ⟨observed_component_bits_polynomial (by norm_num) run8 h8.1,
    observed_component_bits_polynomial (by norm_num) run12 h12.1⟩

end
end SPLP.Counter

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ObservationEncoding
import SPLP.GraphVertexEncoding

namespace SPLP.Counter
open Encoding
noncomputable section

/-- Uniform quadratic bit bound for every named observation, in every legal
counter run and every dimension. The run length is absent from the bound. -/
theorem observation_binary_encoding {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {x : ℝ} (hx : RunObservation run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 1600*(c.log2+1)*(b+1)^2+3 := by
  have hs := ((wolfe_box_exact (c := (c : ℝ)) (by exact_mod_cast hc) b).2 N run).2.2.1
  exact run.observation_binary_encoding (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ c)) le_rfl (vertex_integer_bound (by omega) b ∅)
    (fun _ => vertex_integer_bound (by omega) b _) (fun m hm => (hs m hm).2) hx

theorem observation_real_encoding {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {x : ℝ} (hx : RunObservation run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧
      (rationalBits q : ℝ) ≤ 3203*(b+1 : ℕ)^2*Real.logb 2 c := by
  obtain ⟨q,hq,hb⟩ := observation_binary_encoding hc run hx
  have he := rationalBits_real_bound (by omega : 2 ≤ c) (by omega : 1 ≤ b+1) q hb
  exact ⟨q,hq,by simpa using he⟩

theorem observed_component_bits_bound {c b N : ℕ} (hc : 3 ≤ c)
    (run : WolfeRun (boxOracle (c : ℝ) b) (vertex (widths (c : ℝ) b) ∅) N)
    {B : ℕ} (hB : B ∈ runObservedBitLengths run) :
    B ≤ 1600*(c.log2+1)*(b+1)^2+3 := by
  obtain ⟨x,hx,q,hq,hbits⟩ := hB
  obtain ⟨q',hq',hb⟩ := observation_binary_encoding hc run hx
  have heq : q = q' := by exact_mod_cast hq.trans hq'.symm
  subst q'
  rw [← hbits]
  unfold RatioCertificate.componentBits rationalBits at *
  omega

end
end SPLP.Counter

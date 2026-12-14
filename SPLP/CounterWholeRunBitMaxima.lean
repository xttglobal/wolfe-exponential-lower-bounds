/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterWholeRunMeasurements

namespace SPLP.Counter
open RatioCertificate
noncomputable section

/-- Exact aggregate maximum across every named measurement in any completed
legal run, including all maintained labelings and both deletion conventions. -/
theorem wholeRunBits8_maximum {N : ℕ}
    (run : WolfeRun (boxOracle 3 7) (vertex (widths 3 7) ∅) N) :
    IsGreatest (runObservedBitLengths run) 105 := by
  constructor
  · have hN := wolfeRun_length (c := 3) (by norm_num) run
    have ho := selected_ratio_run_observed run (m := 61) (by omega)
      ⟨6,ratioWitness8_active.1⟩ ratioWitness8_active.2.1 ratioWitness8_active.2.2
    exact ⟨correctionRatio 3 7 61 6,ho,ratioWitness8,ratioWitness8_value.symm,ratioWitness8_bits⟩
  · rintro B ⟨x,hx,z,hz,hbits⟩
    obtain ⟨z',hz',hb⟩ := run_observations8 run hx
    have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
    simpa only [← heq,hbits] using hb

theorem wholeRunBits12_maximum {N : ℕ}
    (run : WolfeRun (boxOracle 3 11) (vertex (widths 3 11) ∅) N) :
    IsGreatest (runObservedBitLengths run) 241 := by
  constructor
  · have hN := wolfeRun_length (c := 3) (by norm_num) run
    have ho := selected_ratio_run_observed run (m := 1021) (by omega)
      ⟨10,ratioWitness12_active.1⟩ ratioWitness12_active.2.1 ratioWitness12_active.2.2
    exact ⟨correctionRatio 3 11 1021 10,ho,ratioWitness12,ratioWitness12_value.symm,ratioWitness12_bits⟩
  · rintro B ⟨x,hx,z,hz,hbits⟩
    obtain ⟨z',hz',hb⟩ := run_observations12 run hx
    have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
    simpa only [← heq,hbits] using hb

/-- Existence and the exact whole-run maxima together rule out vacuity. -/
theorem counter_experimental_bit_maxima :
    (∃ run : WolfeRun (boxOracle 3 7) (vertex (widths 3 7) ∅) (2^7),
      IsGreatest (runObservedBitLengths run) 105) ∧
    (∃ run : WolfeRun (boxOracle 3 11) (vertex (widths 3 11) ∅) (2^11),
      IsGreatest (runObservedBitLengths run) 241) := by
  exact ⟨⟨explicitWolfeRun (c := 3) (by norm_num) 7,wholeRunBits8_maximum _⟩,
    ⟨explicitWolfeRun (c := 3) (by norm_num) 11,wholeRunBits12_maximum _⟩⟩

end
end SPLP.Counter

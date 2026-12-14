/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterMinorObservations

namespace SPLP.Counter
open RatioCertificate
noncomputable section

/-- Observed scalar lengths over complete legal minor executions, rather
than over a separately prescribed list of closed-form measurements. -/
def minorObservedBitLengths (b : ℕ) : Set ℕ := {B | ∃ m, m < 2^b ∧
  ∃ A u n x, MinorObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n x ∧
  ∃ z : ℚ, (z : ℝ) = x ∧ componentBits z = B}

theorem minorObservedBits8_upper : ∀ B ∈ minorObservedBitLengths 7, B ≤ 105 := by
  rintro B ⟨m,hm,A,u,n,x,hobs,z,hz,hbits⟩
  obtain ⟨z',hz',hb⟩ := minor_observations8 hm hobs
  have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
  simpa only [← heq,hbits] using hb

theorem minorObservedBits12_upper : ∀ B ∈ minorObservedBitLengths 11, B ≤ 241 := by
  rintro B ⟨m,hm,A,u,n,x,hobs,z,hz,hbits⟩
  obtain ⟨z',hz',hb⟩ := minor_observations12 hm hobs
  have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
  simpa only [← heq,hbits] using hb

theorem minorObservedBits8_maximum : IsGreatest (minorObservedBitLengths 7) 105 := by
  refine ⟨?_,minorObservedBits8_upper⟩
  obtain ⟨A,u,n,run,_⟩ := (counter_minor_cycle (c := 3) (by norm_num) (by decide : 61 < 2^7)).1
  refine ⟨61,by decide,A,u,n,correctionRatio 3 7 61 6,?_,ratioWitness8,
    ratioWitness8_value.symm,ratioWitness8_bits⟩
  exact selected_ratio_observed (by decide) ⟨6,ratioWitness8_active.1⟩
    ratioWitness8_active.2.1 ratioWitness8_active.2.2 run

theorem minorObservedBits12_maximum : IsGreatest (minorObservedBitLengths 11) 241 := by
  refine ⟨?_,minorObservedBits12_upper⟩
  obtain ⟨A,u,n,run,_⟩ := (counter_minor_cycle (c := 3) (by norm_num) (by decide : 1021 < 2^11)).1
  refine ⟨1021,by decide,A,u,n,correctionRatio 3 11 1021 10,?_,ratioWitness12,
    ratioWitness12_value.symm,ratioWitness12_bits⟩
  exact selected_ratio_observed (by decide) ⟨10,ratioWitness12_active.1⟩
    ratioWitness12_active.2.1 ratioWitness12_active.2.2 run

end
end SPLP.Counter

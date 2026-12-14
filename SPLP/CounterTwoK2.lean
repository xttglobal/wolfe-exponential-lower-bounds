/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalStageCertificate
import SPLP.ForcedWolfeSuffix

/- Generated from the pinned exact trace 2a871a551aa1ee7605d630ca56a9bbba586e3b4d0a3b85082e8a5a6c45c9b57c.
The generator supplies data only; every assertion below is proved in Lean. -/

namespace SPLP.CounterTwo.K2
noncomputable section
open SPLP.RationalCertificate

def V0 : Finset (Fin 2 → ℚ) := {![1, 1]}
def Y0 : Fin 2 → ℚ := ![1, 1]

def P0 : Fin 2 → Fin 2 → ℚ := ![![1, 1], ![-2, -4]]
def A0_0 : Finset (Fin 2) := {⟨0, by decide⟩, ⟨1, by decide⟩}
def W0_0 : Fin 2 → ℚ := ![1, 0]
def Z0_0 : Fin 2 → ℚ := ![(13 / 17), (4 / 17)]
def Q0_0 : Fin 2 → ℚ := ![(5 / 17), (-3 / 17)]
theorem point_0_0 : point P0 A0_0 Z0_0 = Q0_0 := by
  funext r
  fin_cases r <;> norm_num [point, P0, A0_0, Z0_0, Q0_0]
theorem projection_0_0 : Projection P0 A0_0 Z0_0 := by
  apply projection_of_point P0 A0_0 Z0_0 Q0_0
  · norm_num [A0_0, Z0_0]
  · exact point_0_0
  · intro i hi
    fin_cases i <;> (try norm_num [A0_0] at hi) <;>
      norm_num [P0, Q0_0, dot, Fin.sum_univ_succ]

def V1 : Finset (Fin 2 → ℚ) := {![1, 1], ![-2, -4]}
def Y1 : Fin 2 → ℚ := ![(5 / 17), (-3 / 17)]

theorem correction_0_0 : Correction P0 A0_0 W0_0 A0_0 Z0_0 1 := by
  apply Correction.accept projection_0_0
  intro i hi
  fin_cases i <;> (try norm_num [A0_0] at hi) <;> norm_num [Z0_0]

theorem stage_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    WolfeMajorCycle (Counter.boxOracle 2 1) (realSet V0) (vector Y0)
      (realSet V1) (vector Y1) 1 ∧
    IsCorralAt (realSet V1) (vector Y1) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 1) (realSet V0) (vector Y0) C y n →
      C = realSet V1 ∧ y = vector Y1 ∧ n = 1 := by
  have hinj : Function.Injective P0 := by decide
  apply stage P0 V0 V1 Y0 Y1 (P0 (⟨1, by decide⟩ : Fin 2)) W0_0 Z0_0 A0_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y0, P0]
  · norm_num [dot, P0, Y0, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W0_0]
  · norm_num [W0_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P0, W0_0, Y0, Fin.sum_univ_succ]
  · exact point_0_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W0_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W0_0]
  · simpa only [show A0_0 = Finset.univ by decide] using correction_0_0

def P1 : Fin 3 → Fin 2 → ℚ := ![![1, 1], ![-2, -4], ![-2, 1]]
def A1_0 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
def W1_0 : Fin 3 → ℚ := ![(13 / 17), (4 / 17), 0]
def Z1_0 : Fin 3 → ℚ := ![(2 / 3), (1 / 5), (2 / 15)]
def Q1_0 : Fin 2 → ℚ := ![0, 0]
theorem point_1_0 : point P1 A1_0 Z1_0 = Q1_0 := by
  funext r
  fin_cases r <;> norm_num [point, P1, A1_0, Z1_0, Q1_0]
theorem projection_1_0 : Projection P1 A1_0 Z1_0 := by
  apply projection_of_point P1 A1_0 Z1_0 Q1_0
  · norm_num [A1_0, Z1_0]
  · exact point_1_0
  · intro i hi
    fin_cases i <;> (try norm_num [A1_0] at hi) <;>
      norm_num [P1, Q1_0, dot, Fin.sum_univ_succ]

def V2 : Finset (Fin 2 → ℚ) := {![1, 1], ![-2, -4], ![-2, 1]}
def Y2 : Fin 2 → ℚ := ![0, 0]

theorem correction_1_0 : Correction P1 A1_0 W1_0 A1_0 Z1_0 1 := by
  apply Correction.accept projection_1_0
  intro i hi
  fin_cases i <;> (try norm_num [A1_0] at hi) <;> norm_num [Z1_0]

theorem stage_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    WolfeMajorCycle (Counter.boxOracle 2 1) (realSet V1) (vector Y1)
      (realSet V2) (vector Y2) 1 ∧
    IsCorralAt (realSet V2) (vector Y2) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 1) (realSet V1) (vector Y1) C y n →
      C = realSet V2 ∧ y = vector Y2 ∧ n = 1 := by
  have hinj : Function.Injective P1 := by decide
  apply stage P1 V1 V2 Y1 Y2 (P1 (⟨2, by decide⟩ : Fin 3)) W1_0 Z1_0 A1_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y1, P1]
  · norm_num [dot, P1, Y1, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W1_0]
  · norm_num [W1_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P1, W1_0, Y1, Fin.sum_univ_succ]
  · exact point_1_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W1_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W1_0]
  · simpa only [show A1_0 = Finset.univ by decide] using correction_1_0

def suffix_2 (_hc : IsCorralAt (realSet V2) (vector Y2)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 1) (realSet V2) (vector Y2) 0 :=
  .terminal (by
    have hy : vector Y2 = 0 := by
      ext r
      fin_cases r <;> norm_num [vector, Y2]
    rw [hy]
    simp)
def suffix_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 1) (realSet V1) (vector Y1) 1 :=
  let h := stage_1 hc
  .step 1 h.1 h.2.2 (suffix_2 h.2.1)
def suffix_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 1) (realSet V0) (vector Y0) 2 :=
  let h := stage_0 hc
  .step 1 h.1 h.2.2 (suffix_1 h.2.1)
def certificate : ForcedWolfeSuffix (Counter.boxOracle 2 1) (realSet V0) (vector Y0) 2 :=
  suffix_0 (by
    have h := initial_corral Y0
    simpa only [show V0 = {Y0} by decide] using h)
theorem exact_run :
    Nonempty (WolfeRun (Counter.boxOracle 2 1) (Counter.vertex (Counter.widths 2 1) ∅) 2) ∧
    ∀ M, WolfeRun (Counter.boxOracle 2 1) (Counter.vertex (Counter.widths 2 1) ∅) M → M = 2 := by
  have hC : realSet V0 = {vector Y0} := by
    rw [show V0 = {Y0} by decide]
    simp [realSet]
  have hy : vector Y0 = Counter.vertex (Counter.widths 2 1) ∅ := by
    ext r
    fin_cases r <;> norm_num [vector, Y0, Counter.vertex]
  have h : Nonempty (WolfeRun (Counter.boxOracle 2 1) (vector Y0) 2) ∧
      ∀ M, WolfeRun (Counter.boxOracle 2 1) (vector Y0) M → M = 2 :=
    ⟨⟨certificate.to_run hC⟩, fun _ run => certificate.length hC run⟩
  simpa only [hy] using h

end
end SPLP.CounterTwo.K2

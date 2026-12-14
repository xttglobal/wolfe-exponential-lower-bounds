/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalStageCertificate
import SPLP.ForcedWolfeSuffix

/- Generated from the pinned exact trace 2a871a551aa1ee7605d630ca56a9bbba586e3b4d0a3b85082e8a5a6c45c9b57c.
The generator supplies data only; every assertion below is proved in Lean. -/

namespace SPLP.CounterTwo.K3
noncomputable section
open SPLP.RationalCertificate

def V0 : Finset (Fin 3 → ℚ) := {![1, 1, 1]}
def Y0 : Fin 3 → ℚ := ![1, 1, 1]

def P0 : Fin 2 → Fin 3 → ℚ := ![![1, 1, 1], ![-2, -4, -8]]
def A0_0 : Finset (Fin 2) := {⟨0, by decide⟩, ⟨1, by decide⟩}
def W0_0 : Fin 2 → ℚ := ![1, 0]
def Z0_0 : Fin 2 → ℚ := ![(98 / 115), (17 / 115)]
def Q0_0 : Fin 3 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115)]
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

def V1 : Finset (Fin 3 → ℚ) := {![1, 1, 1], ![-2, -4, -8]}
def Y1 : Fin 3 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115)]

theorem correction_0_0 : Correction P0 A0_0 W0_0 A0_0 Z0_0 1 := by
  apply Correction.accept projection_0_0
  intro i hi
  fin_cases i <;> (try norm_num [A0_0] at hi) <;> norm_num [Z0_0]

theorem stage_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V0) (vector Y0)
      (realSet V1) (vector Y1) 1 ∧
    IsCorralAt (realSet V1) (vector Y1) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V0) (vector Y0) C y n →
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

def P1 : Fin 3 → Fin 3 → ℚ := ![![1, 1, 1], ![-2, -4, -8], ![-2, -4, 1]]
def A1_0 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
def W1_0 : Fin 3 → ℚ := ![(98 / 115), (17 / 115), 0]
def Z1_0 : Fin 3 → ℚ := ![(13 / 17), (1 / 9), (19 / 153)]
def Q1_0 : Fin 3 → ℚ := ![(5 / 17), (-3 / 17), 0]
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

def V2 : Finset (Fin 3 → ℚ) := {![1, 1, 1], ![-2, -4, -8], ![-2, -4, 1]}
def Y2 : Fin 3 → ℚ := ![(5 / 17), (-3 / 17), 0]

theorem correction_1_0 : Correction P1 A1_0 W1_0 A1_0 Z1_0 1 := by
  apply Correction.accept projection_1_0
  intro i hi
  fin_cases i <;> (try norm_num [A1_0] at hi) <;> norm_num [Z1_0]

theorem stage_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V1) (vector Y1)
      (realSet V2) (vector Y2) 1 ∧
    IsCorralAt (realSet V2) (vector Y2) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V1) (vector Y1) C y n →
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

def P2 : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![-2, -4, -8], ![-2, -4, 1], ![-2, 1, -8]]
def A2_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W2_0 : Fin 4 → ℚ := ![(13 / 17), (1 / 9), (19 / 153), 0]
def Z2_0 : Fin 4 → ℚ := ![(2 / 3), (-1 / 45), (2 / 9), (2 / 15)]
def Q2_0 : Fin 3 → ℚ := ![0, 0, 0]
theorem point_2_0 : point P2 A2_0 Z2_0 = Q2_0 := by
  funext r
  fin_cases r <;> norm_num [point, P2, A2_0, Z2_0, Q2_0]
theorem projection_2_0 : Projection P2 A2_0 Z2_0 := by
  apply projection_of_point P2 A2_0 Z2_0 Q2_0
  · norm_num [A2_0, Z2_0]
  · exact point_2_0
  · intro i hi
    fin_cases i <;> (try norm_num [A2_0] at hi) <;>
      norm_num [P2, Q2_0, dot, Fin.sum_univ_succ]

def A2_1 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W2_1 : Fin 4 → ℚ := ![(209 / 306), 0, (7 / 34), (1 / 9)]
def Z2_1 : Fin 4 → ℚ := ![(677 / 993), 0, (68 / 331), (112 / 993)]
def Q2_1 : Fin 3 → ℚ := ![(15 / 331), (-9 / 331), (-5 / 331)]
theorem point_2_1 : point P2 A2_1 Z2_1 = Q2_1 := by
  funext r
  fin_cases r <;> norm_num [point, P2, A2_1, Z2_1, Q2_1]
theorem projection_2_1 : Projection P2 A2_1 Z2_1 := by
  apply projection_of_point P2 A2_1 Z2_1 Q2_1
  · norm_num [A2_1, Z2_1]
  · exact point_2_1
  · intro i hi
    fin_cases i <;> (try norm_num [A2_1] at hi) <;>
      norm_num [P2, Q2_1, dot, Fin.sum_univ_succ]

def V3 : Finset (Fin 3 → ℚ) := {![1, 1, 1], ![-2, -4, 1], ![-2, 1, -8]}
def Y3 : Fin 3 → ℚ := ![(15 / 331), (-9 / 331), (-5 / 331)]

theorem correction_2_1 : Correction P2 A2_1 W2_1 A2_1 Z2_1 1 := by
  apply Correction.accept projection_2_1
  intro i hi
  fin_cases i <;> (try norm_num [A2_1] at hi) <;> norm_num [Z2_1]

theorem correction_2_0 : Correction P2 A2_0 W2_0 A2_1 Z2_1 2 := by
  refine Correction.delete (z := Z2_0) (θ := (5 / 6)) (a := ⟨1, by decide⟩) projection_2_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A2_0]
  · norm_num [Z2_0]
  · norm_num [Z2_0, W2_0]
  · norm_num
  · norm_num
  · norm_num [mix, W2_0, Z2_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A2_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W2_0, Z2_0]
  · have htail := (correction_2_1).warm_congr (mix W2_0 Z2_0 (5 / 6)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A2_1] at hi) <;>
        norm_num [W2_1, mix, W2_0, Z2_0])
    simpa only [show A2_0 \ {⟨1, by decide⟩} = A2_1 by decide] using htail

theorem stage_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V2) (vector Y2)
      (realSet V3) (vector Y3) 2 ∧
    IsCorralAt (realSet V3) (vector Y3) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V2) (vector Y2) C y n →
      C = realSet V3 ∧ y = vector Y3 ∧ n = 2 := by
  have hinj : Function.Injective P2 := by decide
  apply stage P2 V2 V3 Y2 Y3 (P2 (⟨3, by decide⟩ : Fin 4)) W2_0 Z2_1 A2_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y2, P2]
  · norm_num [dot, P2, Y2, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W2_0]
  · norm_num [W2_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P2, W2_0, Y2, Fin.sum_univ_succ]
  · exact point_2_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W2_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W2_0]
  · simpa only [show A2_0 = Finset.univ by decide] using correction_2_0

def P3 : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![-2, -4, 1], ![-2, 1, -8], ![-2, 1, 1]]
def A3_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W3_0 : Fin 4 → ℚ := ![(677 / 993), (68 / 331), (112 / 993), 0]
def Z3_0 : Fin 4 → ℚ := ![(2 / 3), (1 / 5), (1 / 9), (1 / 45)]
def Q3_0 : Fin 3 → ℚ := ![0, 0, 0]
theorem point_3_0 : point P3 A3_0 Z3_0 = Q3_0 := by
  funext r
  fin_cases r <;> norm_num [point, P3, A3_0, Z3_0, Q3_0]
theorem projection_3_0 : Projection P3 A3_0 Z3_0 := by
  apply projection_of_point P3 A3_0 Z3_0 Q3_0
  · norm_num [A3_0, Z3_0]
  · exact point_3_0
  · intro i hi
    fin_cases i <;> (try norm_num [A3_0] at hi) <;>
      norm_num [P3, Q3_0, dot, Fin.sum_univ_succ]

def V4 : Finset (Fin 3 → ℚ) := {![1, 1, 1], ![-2, -4, 1], ![-2, 1, -8], ![-2, 1, 1]}
def Y4 : Fin 3 → ℚ := ![0, 0, 0]

theorem correction_3_0 : Correction P3 A3_0 W3_0 A3_0 Z3_0 1 := by
  apply Correction.accept projection_3_0
  intro i hi
  fin_cases i <;> (try norm_num [A3_0] at hi) <;> norm_num [Z3_0]

theorem stage_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V3) (vector Y3)
      (realSet V4) (vector Y4) 1 ∧
    IsCorralAt (realSet V4) (vector Y4) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 2) (realSet V3) (vector Y3) C y n →
      C = realSet V4 ∧ y = vector Y4 ∧ n = 1 := by
  have hinj : Function.Injective P3 := by decide
  apply stage P3 V3 V4 Y3 Y4 (P3 (⟨3, by decide⟩ : Fin 4)) W3_0 Z3_0 A3_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y3, P3]
  · norm_num [dot, P3, Y3, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W3_0]
  · norm_num [W3_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P3, W3_0, Y3, Fin.sum_univ_succ]
  · exact point_3_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W3_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W3_0]
  · simpa only [show A3_0 = Finset.univ by decide] using correction_3_0

def suffix_4 (_hc : IsCorralAt (realSet V4) (vector Y4)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V4) (vector Y4) 0 :=
  .terminal (by
    have hy : vector Y4 = 0 := by
      ext r
      fin_cases r <;> norm_num [vector, Y4]
    rw [hy]
    simp)
def suffix_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V3) (vector Y3) 1 :=
  let h := stage_3 hc
  .step 1 h.1 h.2.2 (suffix_4 h.2.1)
def suffix_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V2) (vector Y2) 2 :=
  let h := stage_2 hc
  .step 2 h.1 h.2.2 (suffix_3 h.2.1)
def suffix_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V1) (vector Y1) 3 :=
  let h := stage_1 hc
  .step 1 h.1 h.2.2 (suffix_2 h.2.1)
def suffix_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V0) (vector Y0) 4 :=
  let h := stage_0 hc
  .step 1 h.1 h.2.2 (suffix_1 h.2.1)
def certificate : ForcedWolfeSuffix (Counter.boxOracle 2 2) (realSet V0) (vector Y0) 4 :=
  suffix_0 (by
    have h := initial_corral Y0
    simpa only [show V0 = {Y0} by decide] using h)
theorem exact_run :
    Nonempty (WolfeRun (Counter.boxOracle 2 2) (Counter.vertex (Counter.widths 2 2) ∅) 4) ∧
    ∀ M, WolfeRun (Counter.boxOracle 2 2) (Counter.vertex (Counter.widths 2 2) ∅) M → M = 4 := by
  have hC : realSet V0 = {vector Y0} := by
    rw [show V0 = {Y0} by decide]
    simp [realSet]
  have hy : vector Y0 = Counter.vertex (Counter.widths 2 2) ∅ := by
    ext r
    fin_cases r <;> norm_num [vector, Y0, Counter.vertex]
  have h : Nonempty (WolfeRun (Counter.boxOracle 2 2) (vector Y0) 4) ∧
      ∀ M, WolfeRun (Counter.boxOracle 2 2) (vector Y0) M → M = 4 :=
    ⟨⟨certificate.to_run hC⟩, fun _ run => certificate.length hC run⟩
  simpa only [hy] using h

end
end SPLP.CounterTwo.K3

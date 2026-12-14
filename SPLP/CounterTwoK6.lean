/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalStageCertificate
import SPLP.ForcedWolfeSuffix

/- Generated from the pinned exact trace 2a871a551aa1ee7605d630ca56a9bbba586e3b4d0a3b85082e8a5a6c45c9b57c.
The generator supplies data only; every assertion below is proved in Lean. -/

namespace SPLP.CounterTwo.K6
noncomputable section
open SPLP.RationalCertificate

def V0 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1]}
def Y0 : Fin 6 → ℚ := ![1, 1, 1, 1, 1, 1]

def P0 : Fin 2 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64]]
def A0_0 : Finset (Fin 2) := {⟨0, by decide⟩, ⟨1, by decide⟩}
def W0_0 : Fin 2 → ℚ := ![1, 0]
def Z0_0 : Fin 2 → ℚ := ![(931 / 953), (22 / 953)]
def Q0_0 : Fin 6 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953)]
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

def V1 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64]}
def Y1 : Fin 6 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953)]

theorem correction_0_0 : Correction P0 A0_0 W0_0 A0_0 Z0_0 1 := by
  apply Correction.accept projection_0_0
  intro i hi
  fin_cases i <;> (try norm_num [A0_0] at hi) <;> norm_num [Z0_0]

theorem stage_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V0) (vector Y0)
      (realSet V1) (vector Y1) 1 ∧
    IsCorralAt (realSet V1) (vector Y1) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V0) (vector Y0) C y n →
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

def P1 : Fin 3 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64], ![-2, -4, -8, -16, -32, 1]]
def A1_0 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
def W1_0 : Fin 3 → ℚ := ![(931 / 953), (22 / 953), 0]
def Z1_0 : Fin 3 → ℚ := ![(1426 / 1493), (1 / 65), (2862 / 97045)]
def Q1_0 : Fin 6 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0]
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

def V2 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64], ![-2, -4, -8, -16, -32, 1]}
def Y2 : Fin 6 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0]

theorem correction_1_0 : Correction P1 A1_0 W1_0 A1_0 Z1_0 1 := by
  apply Correction.accept projection_1_0
  intro i hi
  fin_cases i <;> (try norm_num [A1_0] at hi) <;> norm_num [Z1_0]

theorem stage_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V1) (vector Y1)
      (realSet V2) (vector Y2) 1 ∧
    IsCorralAt (realSet V2) (vector Y2) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V1) (vector Y1) C y n →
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

def P2 : Fin 4 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, -64]]
def A2_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W2_0 : Fin 4 → ℚ := ![(1426 / 1493), (1 / 65), (2862 / 97045), 0]
def Z2_0 : Fin 4 → ℚ := ![(185 / 202), (-16669 / 433290), (903 / 13130), (359 / 6666)]
def Q2_0 : Fin 6 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0]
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
def W2_1 : Fin 4 → ℚ := ![(91601 / 97045), 0, (3951 / 97045), (1 / 65)]
def Z2_1 : Fin 4 → ℚ := ![(6356995 / 6747881), 0, (270147 / 6747881), (120739 / 6747881)]
def Q2_1 : Fin 6 → ℚ := ![(5575223 / 6747881), (4793451 / 6747881), (3229907 / 6747881), (102819 / 6747881), (-2166970 / 6747881), (-1100154 / 6747881)]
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

def V3 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, -64]}
def Y3 : Fin 6 → ℚ := ![(5575223 / 6747881), (4793451 / 6747881), (3229907 / 6747881), (102819 / 6747881), (-2166970 / 6747881), (-1100154 / 6747881)]

theorem correction_2_1 : Correction P2 A2_1 W2_1 A2_1 Z2_1 1 := by
  apply Correction.accept projection_2_1
  intro i hi
  fin_cases i <;> (try norm_num [A2_1] at hi) <;> norm_num [Z2_1]

theorem correction_2_0 : Correction P2 A2_0 W2_0 A2_1 Z2_1 2 := by
  refine Correction.delete (z := Z2_0) (θ := (6666 / 23335)) (a := ⟨1, by decide⟩) projection_2_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A2_0]
  · norm_num [Z2_0]
  · norm_num [Z2_0, W2_0]
  · norm_num
  · norm_num
  · norm_num [mix, W2_0, Z2_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A2_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W2_0, Z2_0]
  · have htail := (correction_2_1).warm_congr (mix W2_0 Z2_0 (6666 / 23335)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A2_1] at hi) <;>
        norm_num [W2_1, mix, W2_0, Z2_0])
    simpa only [show A2_0 \ {⟨1, by decide⟩} = A2_1 by decide] using htail

theorem stage_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V2) (vector Y2)
      (realSet V3) (vector Y3) 2 ∧
    IsCorralAt (realSet V3) (vector Y3) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V2) (vector Y2) C y n →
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

def P3 : Fin 4 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, -64], ![-2, -4, -8, -16, 1, 1]]
def A3_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W3_0 : Fin 4 → ℚ := ![(6356995 / 6747881), (270147 / 6747881), (120739 / 6747881), 0]
def Z3_0 : Fin 4 → ℚ := ![(185 / 202), (1 / 33), (1 / 65), (16669 / 433290)]
def Q3_0 : Fin 6 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0]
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

def V4 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, -64], ![-2, -4, -8, -16, 1, 1]}
def Y4 : Fin 6 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0]

theorem correction_3_0 : Correction P3 A3_0 W3_0 A3_0 Z3_0 1 := by
  apply Correction.accept projection_3_0
  intro i hi
  fin_cases i <;> (try norm_num [A3_0] at hi) <;> norm_num [Z3_0]

theorem stage_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V3) (vector Y3)
      (realSet V4) (vector Y4) 1 ∧
    IsCorralAt (realSet V4) (vector Y4) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V3) (vector Y3) C y n →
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

def P4 : Fin 5 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, -64], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, -64]]
def A4_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W4_0 : Fin 5 → ℚ := ![(185 / 202), (1 / 33), (1 / 65), (16669 / 433290), 0]
def Z4_0 : Fin 5 → ℚ := ![(98 / 115), (-3787 / 64515), (-1871 / 25415), (160309 / 838695), (174 / 1955)]
def Q4_0 : Fin 6 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0]
theorem point_4_0 : point P4 A4_0 Z4_0 = Q4_0 := by
  funext r
  fin_cases r <;> norm_num [point, P4, A4_0, Z4_0, Q4_0]
theorem projection_4_0 : Projection P4 A4_0 Z4_0 := by
  apply projection_of_point P4 A4_0 Z4_0 Q4_0
  · norm_num [A4_0, Z4_0]
  · exact point_4_0
  · intro i hi
    fin_cases i <;> (try norm_num [A4_0] at hi) <;>
      norm_num [P4, Q4_0, dot, Fin.sum_univ_succ]

def A4_1 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W4_1 : Fin 5 → ℚ := ![(23761 / 26260), (32 / 2145), 0, (56207 / 866580), (1 / 65)]
def Z4_1 : Fin 5 → ℚ := ![(1572787 / 1740135), (258647 / 19141485), 0, (420261 / 6380495), (29218 / 1740135)]
def Q4_1 : Fin 6 → ℚ := ![(412697 / 580045), (180679 / 348027), (78001 / 580045), (-121615 / 348027), 0, (-31807 / 348027)]
theorem point_4_1 : point P4 A4_1 Z4_1 = Q4_1 := by
  funext r
  fin_cases r <;> norm_num [point, P4, A4_1, Z4_1, Q4_1]
theorem projection_4_1 : Projection P4 A4_1 Z4_1 := by
  apply projection_of_point P4 A4_1 Z4_1 Q4_1
  · norm_num [A4_1, Z4_1]
  · exact point_4_1
  · intro i hi
    fin_cases i <;> (try norm_num [A4_1] at hi) <;>
      norm_num [P4, Q4_1, dot, Fin.sum_univ_succ]

def V5 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, -64]}
def Y5 : Fin 6 → ℚ := ![(412697 / 580045), (180679 / 348027), (78001 / 580045), (-121615 / 348027), 0, (-31807 / 348027)]

theorem correction_4_1 : Correction P4 A4_1 W4_1 A4_1 Z4_1 1 := by
  apply Correction.accept projection_4_1
  intro i hi
  fin_cases i <;> (try norm_num [A4_1] at hi) <;> norm_num [Z4_1]

theorem correction_4_0 : Correction P4 A4_0 W4_0 A4_1 Z4_1 2 := by
  refine Correction.delete (z := Z4_0) (θ := (391 / 2262)) (a := ⟨2, by decide⟩) projection_4_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A4_0]
  · norm_num [Z4_0]
  · norm_num [Z4_0, W4_0]
  · norm_num
  · norm_num
  · norm_num [mix, W4_0, Z4_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A4_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W4_0, Z4_0]
  · have htail := (correction_4_1).warm_congr (mix W4_0 Z4_0 (391 / 2262)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A4_1] at hi) <;>
        norm_num [W4_1, mix, W4_0, Z4_0])
    simpa only [show A4_0 \ {⟨2, by decide⟩} = A4_1 by decide] using htail

theorem stage_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V4) (vector Y4)
      (realSet V5) (vector Y5) 2 ∧
    IsCorralAt (realSet V5) (vector Y5) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V4) (vector Y4) C y n →
      C = realSet V5 ∧ y = vector Y5 ∧ n = 2 := by
  have hinj : Function.Injective P4 := by decide
  apply stage P4 V4 V5 Y4 Y5 (P4 (⟨4, by decide⟩ : Fin 5)) W4_0 Z4_1 A4_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y4, P4]
  · norm_num [dot, P4, Y4, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W4_0]
  · norm_num [W4_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P4, W4_0, Y4, Fin.sum_univ_succ]
  · exact point_4_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W4_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W4_0]
  · simpa only [show A4_0 = Finset.univ by decide] using correction_4_0

def P5 : Fin 5 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, -64], ![-2, -4, -8, 1, -32, 1]]
def A5_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W5_0 : Fin 5 → ℚ := ![(1572787 / 1740135), (258647 / 19141485), (420261 / 6380495), (29218 / 1740135), 0]
def Z5_0 : Fin 5 → ℚ := ![(98 / 115), (-3787 / 64515), (446 / 3795), (1 / 65), (1871 / 25415)]
def Q5_0 : Fin 6 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0]
theorem point_5_0 : point P5 A5_0 Z5_0 = Q5_0 := by
  funext r
  fin_cases r <;> norm_num [point, P5, A5_0, Z5_0, Q5_0]
theorem projection_5_0 : Projection P5 A5_0 Z5_0 := by
  apply projection_of_point P5 A5_0 Z5_0 Q5_0
  · norm_num [A5_0, Z5_0]
  · exact point_5_0
  · intro i hi
    fin_cases i <;> (try norm_num [A5_0] at hi) <;>
      norm_num [P5, Q5_0, dot, Fin.sum_univ_succ]

def A5_1 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W5_1 : Fin 5 → ℚ := ![(11921 / 13332), 0, (1007 / 13332), (930959 / 56327700), (258647 / 18775900)]
def Z5_1 : Fin 5 → ℚ := ![(421715 / 473191), 0, (35186 / 473191), (1 / 65), (585659 / 30757415)]
def Q5_1 : Fin 6 → ℚ := ![(318763 / 473191), (215811 / 473191), (9907 / 473191), (-124971 / 473191), (-64379 / 473191), 0]
theorem point_5_1 : point P5 A5_1 Z5_1 = Q5_1 := by
  funext r
  fin_cases r <;> norm_num [point, P5, A5_1, Z5_1, Q5_1]
theorem projection_5_1 : Projection P5 A5_1 Z5_1 := by
  apply projection_of_point P5 A5_1 Z5_1 Q5_1
  · norm_num [A5_1, Z5_1]
  · exact point_5_1
  · intro i hi
    fin_cases i <;> (try norm_num [A5_1] at hi) <;>
      norm_num [P5, Q5_1, dot, Fin.sum_univ_succ]

def V6 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, -64], ![-2, -4, -8, 1, -32, 1]}
def Y6 : Fin 6 → ℚ := ![(318763 / 473191), (215811 / 473191), (9907 / 473191), (-124971 / 473191), (-64379 / 473191), 0]

theorem correction_5_1 : Correction P5 A5_1 W5_1 A5_1 Z5_1 1 := by
  apply Correction.accept projection_5_1
  intro i hi
  fin_cases i <;> (try norm_num [A5_1] at hi) <;> norm_num [Z5_1]

theorem correction_5_0 : Correction P5 A5_0 W5_0 A5_1 Z5_1 2 := by
  refine Correction.delete (z := Z5_0) (θ := (101130977 / 540457060)) (a := ⟨1, by decide⟩) projection_5_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A5_0]
  · norm_num [Z5_0]
  · norm_num [Z5_0, W5_0]
  · norm_num
  · norm_num
  · norm_num [mix, W5_0, Z5_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A5_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W5_0, Z5_0]
  · have htail := (correction_5_1).warm_congr (mix W5_0 Z5_0 (101130977 / 540457060)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A5_1] at hi) <;>
        norm_num [W5_1, mix, W5_0, Z5_0])
    simpa only [show A5_0 \ {⟨1, by decide⟩} = A5_1 by decide] using htail

theorem stage_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V5) (vector Y5)
      (realSet V6) (vector Y6) 2 ∧
    IsCorralAt (realSet V6) (vector Y6) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V5) (vector Y5) C y n →
      C = realSet V6 ∧ y = vector Y6 ∧ n = 2 := by
  have hinj : Function.Injective P5 := by decide
  apply stage P5 V5 V6 Y5 Y6 (P5 (⟨4, by decide⟩ : Fin 5)) W5_0 Z5_1 A5_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y5, P5]
  · norm_num [dot, P5, Y5, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W5_0]
  · norm_num [W5_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P5, W5_0, Y5, Fin.sum_univ_succ]
  · exact point_5_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W5_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W5_0]
  · simpa only [show A5_0 = Finset.univ by decide] using correction_5_0

def P6 : Fin 5 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, -64], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64]]
def A6_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W6_0 : Fin 5 → ℚ := ![(421715 / 473191), (35186 / 473191), (1 / 65), (585659 / 30757415), 0]
def Z6_0 : Fin 5 → ℚ := ![(98 / 115), (1 / 17), (-36328 / 838695), (1871 / 25415), (3787 / 64515)]
def Q6_0 : Fin 6 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0]
theorem point_6_0 : point P6 A6_0 Z6_0 = Q6_0 := by
  funext r
  fin_cases r <;> norm_num [point, P6, A6_0, Z6_0, Q6_0]
theorem projection_6_0 : Projection P6 A6_0 Z6_0 := by
  apply projection_of_point P6 A6_0 Z6_0 Q6_0
  · norm_num [A6_0, Z6_0]
  · exact point_6_0
  · intro i hi
    fin_cases i <;> (try norm_num [A6_0] at hi) <;>
      norm_num [P6, Q6_0, dot, Fin.sum_univ_succ]

def A6_1 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W6_1 : Fin 5 → ℚ := ![(27096754 / 30757415), (432371 / 6151483), 0, (205123 / 6151483), (1 / 65)]
def Z6_1 : Fin 5 → ℚ := ![(896065834 / 1017712445), (14264957 / 203542489), 0, (6776173 / 203542489), (16440961 / 1017712445)]
def Q6_1 : Fin 6 → ℚ := ![(652772612 / 1017712445), (81895878 / 203542489), (-77107054 / 1017712445), (-38961780 / 203542489), (-20071220 / 203542489), (-10190004 / 203542489)]
theorem point_6_1 : point P6 A6_1 Z6_1 = Q6_1 := by
  funext r
  fin_cases r <;> norm_num [point, P6, A6_1, Z6_1, Q6_1]
theorem projection_6_1 : Projection P6 A6_1 Z6_1 := by
  apply projection_of_point P6 A6_1 Z6_1 Q6_1
  · norm_num [A6_1, Z6_1]
  · exact point_6_1
  · intro i hi
    fin_cases i <;> (try norm_num [A6_1] at hi) <;>
      norm_num [P6, Q6_1, dot, Fin.sum_univ_succ]

def V7 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64]}
def Y7 : Fin 6 → ℚ := ![(652772612 / 1017712445), (81895878 / 203542489), (-77107054 / 1017712445), (-38961780 / 203542489), (-20071220 / 203542489), (-10190004 / 203542489)]

theorem correction_6_1 : Correction P6 A6_1 W6_1 A6_1 Z6_1 1 := by
  apply Correction.accept projection_6_1
  intro i hi
  fin_cases i <;> (try norm_num [A6_1] at hi) <;> norm_num [Z6_1]

theorem correction_6_0 : Correction P6 A6_0 W6_0 A6_1 Z6_1 2 := by
  refine Correction.delete (z := Z6_0) (θ := (12903 / 49231)) (a := ⟨2, by decide⟩) projection_6_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A6_0]
  · norm_num [Z6_0]
  · norm_num [Z6_0, W6_0]
  · norm_num
  · norm_num
  · norm_num [mix, W6_0, Z6_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A6_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W6_0, Z6_0]
  · have htail := (correction_6_1).warm_congr (mix W6_0 Z6_0 (12903 / 49231)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A6_1] at hi) <;>
        norm_num [W6_1, mix, W6_0, Z6_0])
    simpa only [show A6_0 \ {⟨2, by decide⟩} = A6_1 by decide] using htail

theorem stage_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V6) (vector Y6)
      (realSet V7) (vector Y7) 2 ∧
    IsCorralAt (realSet V7) (vector Y7) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V6) (vector Y6) C y n →
      C = realSet V7 ∧ y = vector Y7 ∧ n = 2 := by
  have hinj : Function.Injective P6 := by decide
  apply stage P6 V6 V7 Y6 Y7 (P6 (⟨4, by decide⟩ : Fin 5)) W6_0 Z6_1 A6_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y6, P6]
  · norm_num [dot, P6, Y6, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W6_0]
  · norm_num [W6_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P6, W6_0, Y6, Fin.sum_univ_succ]
  · exact point_6_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W6_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W6_0]
  · simpa only [show A6_0 = Finset.univ by decide] using correction_6_0

def P7 : Fin 5 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64], ![-2, -4, 1, 1, 1, 1]]
def A7_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W7_0 : Fin 5 → ℚ := ![(896065834 / 1017712445), (14264957 / 203542489), (6776173 / 203542489), (16440961 / 1017712445), 0]
def Z7_0 : Fin 5 → ℚ := ![(13 / 17), (6106501 / 101487482), (9334927 / 304462446), (1570693 / 101487482), (667619131 / 5175861582)]
def Q7_0 : Fin 6 → ℚ := ![(5 / 17), (-3 / 17), (4387955 / 101487482), (-2323035 / 101487482), (-1196715 / 101487482), (-607563 / 101487482)]
theorem point_7_0 : point P7 A7_0 Z7_0 = Q7_0 := by
  funext r
  fin_cases r <;> norm_num [point, P7, A7_0, Z7_0, Q7_0]
theorem projection_7_0 : Projection P7 A7_0 Z7_0 := by
  apply projection_of_point P7 A7_0 Z7_0 Q7_0
  · norm_num [A7_0, Z7_0]
  · exact point_7_0
  · intro i hi
    fin_cases i <;> (try norm_num [A7_0] at hi) <;>
      norm_num [P7, Q7_0, dot, Fin.sum_univ_succ]

def V8 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64], ![-2, -4, 1, 1, 1, 1]}
def Y8 : Fin 6 → ℚ := ![(5 / 17), (-3 / 17), (4387955 / 101487482), (-2323035 / 101487482), (-1196715 / 101487482), (-607563 / 101487482)]

theorem correction_7_0 : Correction P7 A7_0 W7_0 A7_0 Z7_0 1 := by
  apply Correction.accept projection_7_0
  intro i hi
  fin_cases i <;> (try norm_num [A7_0] at hi) <;> norm_num [Z7_0]

theorem stage_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V7) (vector Y7)
      (realSet V8) (vector Y8) 1 ∧
    IsCorralAt (realSet V8) (vector Y8) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V7) (vector Y7) C y n →
      C = realSet V8 ∧ y = vector Y8 ∧ n = 1 := by
  have hinj : Function.Injective P7 := by decide
  apply stage P7 V7 V8 Y7 Y8 (P7 (⟨4, by decide⟩ : Fin 5)) W7_0 Z7_0 A7_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y7, P7]
  · norm_num [dot, P7, Y7, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W7_0]
  · norm_num [W7_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P7, W7_0, Y7, Fin.sum_univ_succ]
  · exact point_7_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W7_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W7_0]
  · simpa only [show A7_0 = Finset.univ by decide] using correction_7_0

def P8 : Fin 6 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1]]
def A8_0 : Finset (Fin 6) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
def W8_0 : Fin 6 → ℚ := ![(13 / 17), (6106501 / 101487482), (9334927 / 304462446), (1570693 / 101487482), (667619131 / 5175861582), 0]
def Z8_0 : Fin 6 → ℚ := ![(452827442 / 603408549), (11306747 / 201136183), (17867297 / 603408549), (76462643 / 5028404575), (77918482 / 603408549), (292489246 / 15085213725)]
def Q8_0 : Fin 6 → ℚ := ![(50555076 / 201136183), (-151665228 / 1005680915), (-16851692 / 201136183), (8921484 / 201136183), (4595916 / 201136183), (11666556 / 1005680915)]
theorem point_8_0 : point P8 A8_0 Z8_0 = Q8_0 := by
  funext r
  fin_cases r <;> norm_num [point, P8, A8_0, Z8_0, Q8_0]
theorem projection_8_0 : Projection P8 A8_0 Z8_0 := by
  apply projection_of_point P8 A8_0 Z8_0 Q8_0
  · norm_num [A8_0, Z8_0]
  · exact point_8_0
  · intro i hi
    fin_cases i <;> (try norm_num [A8_0] at hi) <;>
      norm_num [P8, Q8_0, dot, Fin.sum_univ_succ]

def V9 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1]}
def Y9 : Fin 6 → ℚ := ![(50555076 / 201136183), (-151665228 / 1005680915), (-16851692 / 201136183), (8921484 / 201136183), (4595916 / 201136183), (11666556 / 1005680915)]

theorem correction_8_0 : Correction P8 A8_0 W8_0 A8_0 Z8_0 1 := by
  apply Correction.accept projection_8_0
  intro i hi
  fin_cases i <;> (try norm_num [A8_0] at hi) <;> norm_num [Z8_0]

theorem stage_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V8) (vector Y8)
      (realSet V9) (vector Y9) 1 ∧
    IsCorralAt (realSet V9) (vector Y9) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V8) (vector Y8) C y n →
      C = realSet V9 ∧ y = vector Y9 ∧ n = 1 := by
  have hinj : Function.Injective P8 := by decide
  apply stage P8 V8 V9 Y8 Y9 (P8 (⟨5, by decide⟩ : Fin 6)) W8_0 Z8_0 A8_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y8, P8]
  · norm_num [dot, P8, Y8, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W8_0]
  · norm_num [W8_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P8, W8_0, Y8, Fin.sum_univ_succ]
  · exact point_8_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W8_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W8_0]
  · simpa only [show A8_0 = Finset.univ by decide] using correction_8_0

def P9 : Fin 7 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, -8, 1, 1, -64], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64]]
def A9_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W9_0 : Fin 7 → ℚ := ![(452827442 / 603408549), (11306747 / 201136183), (17867297 / 603408549), (76462643 / 5028404575), (77918482 / 603408549), (292489246 / 15085213725), 0]
def Z9_0 : Fin 7 → ℚ := ![(2 / 3), (2969 / 109395), (-151 / 109395), (-1783 / 109395), (2316 / 12155), (2224 / 21879), (3466 / 109395)]
def Q9_0 : Fin 6 → ℚ := ![0, 0, 0, 0, 0, 0]
theorem point_9_0 : point P9 A9_0 Z9_0 = Q9_0 := by
  funext r
  fin_cases r <;> norm_num [point, P9, A9_0, Z9_0, Q9_0]
theorem projection_9_0 : Projection P9 A9_0 Z9_0 := by
  apply projection_of_point P9 A9_0 Z9_0 Q9_0
  · norm_num [A9_0, Z9_0]
  · exact point_9_0
  · intro i hi
    fin_cases i <;> (try norm_num [A9_0] at hi) <;>
      norm_num [P9, Q9_0, dot, Fin.sum_univ_succ]

def A9_1 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W9_1 : Fin 7 → ℚ := ![(2130066064 / 3000047811), (210910512 / 5000079685), (219791456 / 15000239055), 0, (2381586361 / 15000239055), (886411453 / 15000239055), (76462643 / 5000079685)]
def Z9_1 : Fin 7 → ℚ := ![(2164055932 / 3051032613), (42551016 / 1017010871), (43610920 / 3051032613), 0, (485754863 / 3051032613), (182187899 / 3051032613), (15923317 / 1017010871)]
def Q9_1 : Fin 6 → ℚ := ![(130034190 / 1017010871), (-78020514 / 1017010871), (-43344730 / 1017010871), (22947210 / 1017010871), (11821290 / 1017010871), (-18004734 / 1017010871)]
theorem point_9_1 : point P9 A9_1 Z9_1 = Q9_1 := by
  funext r
  fin_cases r <;> norm_num [point, P9, A9_1, Z9_1, Q9_1]
theorem projection_9_1 : Projection P9 A9_1 Z9_1 := by
  apply projection_of_point P9 A9_1 Z9_1 Q9_1
  · norm_num [A9_1, Z9_1]
  · exact point_9_1
  · intro i hi
    fin_cases i <;> (try norm_num [A9_1] at hi) <;>
      norm_num [P9, Q9_1, dot, Fin.sum_univ_succ]

def V10 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64]}
def Y10 : Fin 6 → ℚ := ![(130034190 / 1017010871), (-78020514 / 1017010871), (-43344730 / 1017010871), (22947210 / 1017010871), (11821290 / 1017010871), (-18004734 / 1017010871)]

theorem correction_9_1 : Correction P9 A9_1 W9_1 A9_1 Z9_1 1 := by
  apply Correction.accept projection_9_1
  intro i hi
  fin_cases i <;> (try norm_num [A9_1] at hi) <;> norm_num [Z9_1]

theorem correction_9_0 : Correction P9 A9_0 W9_0 A9_1 Z9_1 2 := by
  refine Correction.delete (z := Z9_0) (θ := (1672926166197 / 3466055237642)) (a := ⟨3, by decide⟩) projection_9_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A9_0]
  · norm_num [Z9_0]
  · norm_num [Z9_0, W9_0]
  · norm_num
  · norm_num
  · norm_num [mix, W9_0, Z9_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A9_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W9_0, Z9_0]
  · have htail := (correction_9_1).warm_congr (mix W9_0 Z9_0 (1672926166197 / 3466055237642)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A9_1] at hi) <;>
        norm_num [W9_1, mix, W9_0, Z9_0])
    simpa only [show A9_0 \ {⟨3, by decide⟩} = A9_1 by decide] using htail

theorem stage_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V9) (vector Y9)
      (realSet V10) (vector Y10) 2 ∧
    IsCorralAt (realSet V10) (vector Y10) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V9) (vector Y9) C y n →
      C = realSet V10 ∧ y = vector Y10 ∧ n = 2 := by
  have hinj : Function.Injective P9 := by decide
  apply stage P9 V9 V10 Y9 Y10 (P9 (⟨6, by decide⟩ : Fin 7)) W9_0 Z9_1 A9_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y9, P9]
  · norm_num [dot, P9, Y9, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W9_0]
  · norm_num [W9_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P9, W9_0, Y9, Fin.sum_univ_succ]
  · exact point_9_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W9_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W9_0]
  · simpa only [show A9_0 = Finset.univ by decide] using correction_9_0

def P10 : Fin 7 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, -8, 1, -32, 1], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64], ![-2, 1, 1, -16, -32, 1]]
def A10_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W10_0 : Fin 7 → ℚ := ![(2164055932 / 3051032613), (42551016 / 1017010871), (43610920 / 3051032613), (485754863 / 3051032613), (182187899 / 3051032613), (15923317 / 1017010871), 0]
def Z10_0 : Fin 7 → ℚ := ![(2 / 3), (548 / 25245), (-172 / 25245), (4673 / 25245), (2429 / 25245), (1 / 65), (7132 / 328185)]
def Q10_0 : Fin 6 → ℚ := ![0, 0, 0, 0, 0, 0]
theorem point_10_0 : point P10 A10_0 Z10_0 = Q10_0 := by
  funext r
  fin_cases r <;> norm_num [point, P10, A10_0, Z10_0, Q10_0]
theorem projection_10_0 : Projection P10 A10_0 Z10_0 := by
  apply projection_of_point P10 A10_0 Z10_0 Q10_0
  · norm_num [A10_0, Z10_0]
  · exact point_10_0
  · intro i hi
    fin_cases i <;> (try norm_num [A10_0] at hi) <;>
      norm_num [P10, Q10_0, dot, Fin.sum_univ_succ]

def A10_1 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W10_1 : Fin 7 → ℚ := ![(11930944 / 17534571), (494576 / 17534571), 0, (3099181 / 17534571), (1480513 / 17534571), (15283471 / 987780833), (43610920 / 2963342499)]
def Z10_1 : Fin 7 → ℚ := ![(6160547 / 9059898), (252643 / 9059898), 0, (801379 / 4529949), (383707 / 4529949), (1 / 65), (4457471 / 294446685)]
def Q10_1 : Fin 6 → ℚ := ![(120615 / 3019966), (-72369 / 3019966), (-40205 / 3019966), (21285 / 3019966), (-10965 / 1509983), 0]
theorem point_10_1 : point P10 A10_1 Z10_1 = Q10_1 := by
  funext r
  fin_cases r <;> norm_num [point, P10, A10_1, Z10_1, Q10_1]
theorem projection_10_1 : Projection P10 A10_1 Z10_1 := by
  apply projection_of_point P10 A10_1 Z10_1 Q10_1
  · norm_num [A10_1, Z10_1]
  · exact point_10_1
  · intro i hi
    fin_cases i <;> (try norm_num [A10_1] at hi) <;>
      norm_num [P10, Q10_1, dot, Fin.sum_univ_succ]

def V11 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64], ![-2, 1, 1, -16, -32, 1]}
def Y11 : Fin 6 → ℚ := ![(120615 / 3019966), (-72369 / 3019966), (-40205 / 3019966), (21285 / 3019966), (-10965 / 1509983), 0]

theorem correction_10_1 : Correction P10 A10_1 W10_1 A10_1 Z10_1 1 := by
  apply Correction.accept projection_10_1
  intro i hi
  fin_cases i <;> (try norm_num [A10_1] at hi) <;> norm_num [Z10_1]

theorem correction_10_0 : Correction P10 A10_0 W10_0 A10_1 Z10_1 2 := by
  refine Correction.delete (z := Z10_0) (θ := (91746472950 / 135477940403)) (a := ⟨2, by decide⟩) projection_10_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A10_0]
  · norm_num [Z10_0]
  · norm_num [Z10_0, W10_0]
  · norm_num
  · norm_num
  · norm_num [mix, W10_0, Z10_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A10_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W10_0, Z10_0]
  · have htail := (correction_10_1).warm_congr (mix W10_0 Z10_0 (91746472950 / 135477940403)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A10_1] at hi) <;>
        norm_num [W10_1, mix, W10_0, Z10_0])
    simpa only [show A10_0 \ {⟨2, by decide⟩} = A10_1 by decide] using htail

theorem stage_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V10) (vector Y10)
      (realSet V11) (vector Y11) 2 ∧
    IsCorralAt (realSet V11) (vector Y11) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V10) (vector Y10) C y n →
      C = realSet V11 ∧ y = vector Y11 ∧ n = 2 := by
  have hinj : Function.Injective P10 := by decide
  apply stage P10 V10 V11 Y10 Y11 (P10 (⟨6, by decide⟩ : Fin 7)) W10_0 Z10_1 A10_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y10, P10]
  · norm_num [dot, P10, Y10, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W10_0]
  · norm_num [W10_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P10, W10_0, Y10, Fin.sum_univ_succ]
  · exact point_10_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W10_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W10_0]
  · simpa only [show A10_0 = Finset.univ by decide] using correction_10_0

def P11 : Fin 7 → Fin 6 → ℚ := ![![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64], ![-2, 1, 1, -16, -32, 1], ![-2, 1, 1, -16, 1, -64]]
def A11_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W11_0 : Fin 7 → ℚ := ![(6160547 / 9059898), (252643 / 9059898), (801379 / 4529949), (383707 / 4529949), (1 / 65), (4457471 / 294446685), 0]
def Z11_0 : Fin 7 → ℚ := ![(2 / 3), (14 / 765), (139 / 765), (71 / 765), (113 / 21879), (50 / 1989), (86 / 8415)]
def Q11_0 : Fin 6 → ℚ := ![0, 0, 0, 0, 0, 0]
theorem point_11_0 : point P11 A11_0 Z11_0 = Q11_0 := by
  funext r
  fin_cases r <;> norm_num [point, P11, A11_0, Z11_0, Q11_0]
theorem projection_11_0 : Projection P11 A11_0 Z11_0 := by
  apply projection_of_point P11 A11_0 Z11_0 Q11_0
  · norm_num [A11_0, Z11_0]
  · exact point_11_0
  · intro i hi
    fin_cases i <;> (try norm_num [A11_0] at hi) <;>
      norm_num [P11, Q11_0, dot, Fin.sum_univ_succ]

def V12 : Finset (Fin 6 → ℚ) := {![1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1], ![-2, -4, 1, 1, 1, 1], ![-2, 1, -8, 1, 1, 1], ![-2, 1, 1, -16, -32, -64], ![-2, 1, 1, -16, -32, 1], ![-2, 1, 1, -16, 1, -64]}
def Y12 : Fin 6 → ℚ := ![0, 0, 0, 0, 0, 0]

theorem correction_11_0 : Correction P11 A11_0 W11_0 A11_0 Z11_0 1 := by
  apply Correction.accept projection_11_0
  intro i hi
  fin_cases i <;> (try norm_num [A11_0] at hi) <;> norm_num [Z11_0]

theorem stage_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V11) (vector Y11)
      (realSet V12) (vector Y12) 1 ∧
    IsCorralAt (realSet V12) (vector Y12) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 5) (realSet V11) (vector Y11) C y n →
      C = realSet V12 ∧ y = vector Y12 ∧ n = 1 := by
  have hinj : Function.Injective P11 := by decide
  apply stage P11 V11 V12 Y11 Y12 (P11 (⟨6, by decide⟩ : Fin 7)) W11_0 Z11_0 A11_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y11, P11]
  · norm_num [dot, P11, Y11, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W11_0]
  · norm_num [W11_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P11, W11_0, Y11, Fin.sum_univ_succ]
  · exact point_11_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W11_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W11_0]
  · simpa only [show A11_0 = Finset.univ by decide] using correction_11_0

def suffix_12 (_hc : IsCorralAt (realSet V12) (vector Y12)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V12) (vector Y12) 0 :=
  .terminal (by
    have hy : vector Y12 = 0 := by
      ext r
      fin_cases r <;> norm_num [vector, Y12]
    rw [hy]
    simp)
def suffix_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V11) (vector Y11) 1 :=
  let h := stage_11 hc
  .step 1 h.1 h.2.2 (suffix_12 h.2.1)
def suffix_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V10) (vector Y10) 2 :=
  let h := stage_10 hc
  .step 2 h.1 h.2.2 (suffix_11 h.2.1)
def suffix_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V9) (vector Y9) 3 :=
  let h := stage_9 hc
  .step 2 h.1 h.2.2 (suffix_10 h.2.1)
def suffix_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V8) (vector Y8) 4 :=
  let h := stage_8 hc
  .step 1 h.1 h.2.2 (suffix_9 h.2.1)
def suffix_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V7) (vector Y7) 5 :=
  let h := stage_7 hc
  .step 1 h.1 h.2.2 (suffix_8 h.2.1)
def suffix_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V6) (vector Y6) 6 :=
  let h := stage_6 hc
  .step 2 h.1 h.2.2 (suffix_7 h.2.1)
def suffix_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V5) (vector Y5) 7 :=
  let h := stage_5 hc
  .step 2 h.1 h.2.2 (suffix_6 h.2.1)
def suffix_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V4) (vector Y4) 8 :=
  let h := stage_4 hc
  .step 2 h.1 h.2.2 (suffix_5 h.2.1)
def suffix_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V3) (vector Y3) 9 :=
  let h := stage_3 hc
  .step 1 h.1 h.2.2 (suffix_4 h.2.1)
def suffix_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V2) (vector Y2) 10 :=
  let h := stage_2 hc
  .step 2 h.1 h.2.2 (suffix_3 h.2.1)
def suffix_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V1) (vector Y1) 11 :=
  let h := stage_1 hc
  .step 1 h.1 h.2.2 (suffix_2 h.2.1)
def suffix_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V0) (vector Y0) 12 :=
  let h := stage_0 hc
  .step 1 h.1 h.2.2 (suffix_1 h.2.1)
def certificate : ForcedWolfeSuffix (Counter.boxOracle 2 5) (realSet V0) (vector Y0) 12 :=
  suffix_0 (by
    have h := initial_corral Y0
    simpa only [show V0 = {Y0} by decide] using h)
theorem exact_run :
    Nonempty (WolfeRun (Counter.boxOracle 2 5) (Counter.vertex (Counter.widths 2 5) ∅) 12) ∧
    ∀ M, WolfeRun (Counter.boxOracle 2 5) (Counter.vertex (Counter.widths 2 5) ∅) M → M = 12 := by
  have hC : realSet V0 = {vector Y0} := by
    rw [show V0 = {Y0} by decide]
    simp [realSet]
  have hy : vector Y0 = Counter.vertex (Counter.widths 2 5) ∅ := by
    ext r
    fin_cases r <;> norm_num [vector, Y0, Counter.vertex]
  have h : Nonempty (WolfeRun (Counter.boxOracle 2 5) (vector Y0) 12) ∧
      ∀ M, WolfeRun (Counter.boxOracle 2 5) (vector Y0) M → M = 12 :=
    ⟨⟨certificate.to_run hC⟩, fun _ run => certificate.length hC run⟩
  simpa only [hy] using h

end
end SPLP.CounterTwo.K6

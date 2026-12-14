/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalStageCertificate
import SPLP.ForcedWolfeSuffix

/- Generated from the pinned exact trace 2a871a551aa1ee7605d630ca56a9bbba586e3b4d0a3b85082e8a5a6c45c9b57c.
The generator supplies data only; every assertion below is proved in Lean. -/

namespace SPLP.CounterTwo.K7
noncomputable section
open SPLP.RationalCertificate

def V0 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1]}
def Y0 : Fin 7 → ℚ := ![1, 1, 1, 1, 1, 1, 1]

def P0 : Fin 2 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128]]
def A0_0 : Finset (Fin 2) := {⟨0, by decide⟩, ⟨1, by decide⟩}
def W0_0 : Fin 2 → ℚ := ![1, 0]
def Z0_0 : Fin 2 → ℚ := ![(254 / 257), (3 / 257)]
def Q0_0 : Fin 7 → ℚ := ![(248 / 257), (242 / 257), (230 / 257), (206 / 257), (158 / 257), (62 / 257), (-130 / 257)]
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

def V1 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128]}
def Y1 : Fin 7 → ℚ := ![(248 / 257), (242 / 257), (230 / 257), (206 / 257), (158 / 257), (62 / 257), (-130 / 257)]

theorem correction_0_0 : Correction P0 A0_0 W0_0 A0_0 Z0_0 1 := by
  apply Correction.accept projection_0_0
  intro i hi
  fin_cases i <;> (try norm_num [A0_0] at hi) <;> norm_num [Z0_0]

theorem stage_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V0) (vector Y0)
      (realSet V1) (vector Y1) 1 ∧
    IsCorralAt (realSet V1) (vector Y1) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V0) (vector Y0) C y n →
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

def P1 : Fin 3 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128], ![-2, -4, -8, -16, -32, -64, 1]]
def A1_0 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
def W1_0 : Fin 3 → ℚ := ![(254 / 257), (3 / 257), 0]
def Z1_0 : Fin 3 → ℚ := ![(931 / 953), (1 / 129), (1885 / 122937)]
def Q1_0 : Fin 7 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953), 0]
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

def V2 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128], ![-2, -4, -8, -16, -32, -64, 1]}
def Y2 : Fin 7 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953), 0]

theorem correction_1_0 : Correction P1 A1_0 W1_0 A1_0 Z1_0 1 := by
  apply Correction.accept projection_1_0
  intro i hi
  fin_cases i <;> (try norm_num [A1_0] at hi) <;> norm_num [Z1_0]

theorem stage_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V1) (vector Y1)
      (realSet V2) (vector Y2) 1 ∧
    IsCorralAt (realSet V2) (vector Y2) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V1) (vector Y1) C y n →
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

def P2 : Fin 4 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, -128]]
def A2_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W2_0 : Fin 4 → ℚ := ![(931 / 953), (1 / 129), (1885 / 122937), 0]
def Z2_0 : Fin 4 → ℚ := ![(1426 / 1493), (-272153 / 12518805), (7150 / 192597), (2862 / 97045)]
def Q2_0 : Fin 7 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0]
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
def W2_1 : Fin 4 → ℚ := ![(716369 / 737622), 0, (15535 / 737622), (1 / 129)]
def Z2_1 : Fin 4 → ℚ := ![(98436451 / 101461163), 0, (2101060 / 101461163), (923652 / 101461163)]
def Q2_1 : Fin 7 → ℚ := ![(92387027 / 101461163), (86337603 / 101461163), (74238755 / 101461163), (50041059 / 101461163), (1645667 / 101461163), (-35107737 / 101461163), (-17689945 / 101461163)]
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

def V3 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, -128]}
def Y3 : Fin 7 → ℚ := ![(92387027 / 101461163), (86337603 / 101461163), (74238755 / 101461163), (50041059 / 101461163), (1645667 / 101461163), (-35107737 / 101461163), (-17689945 / 101461163)]

theorem correction_2_1 : Correction P2 A2_1 W2_1 A2_1 Z2_1 1 := by
  apply Correction.accept projection_2_1
  intro i hi
  fin_cases i <;> (try norm_num [A2_1] at hi) <;> norm_num [Z2_1]

theorem correction_2_0 : Correction P2 A2_0 W2_0 A2_1 Z2_1 2 := by
  refine Correction.delete (z := Z2_0) (θ := (97045 / 369198)) (a := ⟨1, by decide⟩) projection_2_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A2_0]
  · norm_num [Z2_0]
  · norm_num [Z2_0, W2_0]
  · norm_num
  · norm_num
  · norm_num [mix, W2_0, Z2_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A2_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W2_0, Z2_0]
  · have htail := (correction_2_1).warm_congr (mix W2_0 Z2_0 (97045 / 369198)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A2_1] at hi) <;>
        norm_num [W2_1, mix, W2_0, Z2_0])
    simpa only [show A2_0 \ {⟨1, by decide⟩} = A2_1 by decide] using htail

theorem stage_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V2) (vector Y2)
      (realSet V3) (vector Y3) 2 ∧
    IsCorralAt (realSet V3) (vector Y3) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V2) (vector Y2) C y n →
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

def P3 : Fin 4 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, -128], ![-2, -4, -8, -16, -32, 1, 1]]
def A3_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W3_0 : Fin 4 → ℚ := ![(98436451 / 101461163), (2101060 / 101461163), (923652 / 101461163), 0]
def Z3_0 : Fin 4 → ℚ := ![(1426 / 1493), (1 / 65), (1 / 129), (272153 / 12518805)]
def Q3_0 : Fin 7 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0]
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

def V4 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, -128], ![-2, -4, -8, -16, -32, 1, 1]}
def Y4 : Fin 7 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0]

theorem correction_3_0 : Correction P3 A3_0 W3_0 A3_0 Z3_0 1 := by
  apply Correction.accept projection_3_0
  intro i hi
  fin_cases i <;> (try norm_num [A3_0] at hi) <;> norm_num [Z3_0]

theorem stage_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V3) (vector Y3)
      (realSet V4) (vector Y4) 1 ∧
    IsCorralAt (realSet V4) (vector Y4) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V3) (vector Y3) C y n →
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

def P4 : Fin 5 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, -128], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, -128]]
def A4_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W4_0 : Fin 5 → ℚ := ![(1426 / 1493), (1 / 65), (1 / 129), (272153 / 12518805), 0]
def Z4_0 : Fin 5 → ℚ := ![(185 / 202), (-16669 / 433290), (-4405 / 95546), (356722 / 3105245), (359 / 6666)]
def Q4_0 : Fin 7 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0, 0]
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
def W4_1 : Fin 5 → ℚ := ![(60955 / 64199), (64 / 8385), 0, (146661 / 4172935), (1 / 129)]
def Z4_1 : Fin 5 → ℚ := ![(2665835 / 2809441), (3742018 / 547840995), 0, (6524949 / 182613665), (72097 / 8428323)]
def Q4_1 : Fin 7 → ℚ := ![(2378623 / 2809441), (2091411 / 2809441), (1516987 / 2809441), (368139 / 2809441), (-1136490 / 2809441), 0, (-290730 / 2809441)]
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

def V5 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, -128]}
def Y5 : Fin 7 → ℚ := ![(2378623 / 2809441), (2091411 / 2809441), (1516987 / 2809441), (368139 / 2809441), (-1136490 / 2809441), 0, (-290730 / 2809441)]

theorem correction_4_1 : Correction P4 A4_1 W4_1 A4_1 Z4_1 1 := by
  apply Correction.accept projection_4_1
  intro i hi
  fin_cases i <;> (try norm_num [A4_1] at hi) <;> norm_num [Z4_1]

theorem correction_4_0 : Correction P4 A4_0 W4_0 A4_1 Z4_1 2 := by
  refine Correction.delete (z := Z4_0) (θ := (2222 / 15437)) (a := ⟨2, by decide⟩) projection_4_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A4_0]
  · norm_num [Z4_0]
  · norm_num [Z4_0, W4_0]
  · norm_num
  · norm_num
  · norm_num [mix, W4_0, Z4_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A4_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W4_0, Z4_0]
  · have htail := (correction_4_1).warm_congr (mix W4_0 Z4_0 (2222 / 15437)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A4_1] at hi) <;>
        norm_num [W4_1, mix, W4_0, Z4_0])
    simpa only [show A4_0 \ {⟨2, by decide⟩} = A4_1 by decide] using htail

theorem stage_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V4) (vector Y4)
      (realSet V5) (vector Y5) 2 ∧
    IsCorralAt (realSet V5) (vector Y5) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V4) (vector Y4) C y n →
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

def P5 : Fin 5 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, -128], ![-2, -4, -8, -16, 1, -64, 1]]
def A5_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W5_0 : Fin 5 → ℚ := ![(2665835 / 2809441), (3742018 / 547840995), (6524949 / 182613665), (72097 / 8428323), 0]
def Z5_0 : Fin 5 → ℚ := ![(185 / 202), (-16669 / 433290), (903 / 13130), (1 / 129), (4405 / 95546)]
def Q5_0 : Fin 7 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0, 0]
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
def W5_1 : Fin 5 → ℚ := ![(91601 / 97045), 0, (3951 / 97045), (4539653 / 538308615), (3742018 / 538308615)]
def Z5_1 : Fin 5 → ℚ := ![(6356995 / 6747881), 0, (270147 / 6747881), (1 / 129), (8827450 / 870476649)]
def Q5_1 : Fin 7 → ℚ := ![(5575223 / 6747881), (4793451 / 6747881), (3229907 / 6747881), (102819 / 6747881), (-2166970 / 6747881), (-1100154 / 6747881), 0]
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

def V6 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, -128], ![-2, -4, -8, -16, 1, -64, 1]}
def Y6 : Fin 7 → ℚ := ![(5575223 / 6747881), (4793451 / 6747881), (3229907 / 6747881), (102819 / 6747881), (-2166970 / 6747881), (-1100154 / 6747881), 0]

theorem correction_5_1 : Correction P5 A5_1 W5_1 A5_1 Z5_1 1 := by
  apply Correction.accept projection_5_1
  intro i hi
  fin_cases i <;> (try norm_num [A5_1] at hi) <;> norm_num [Z5_1]

theorem correction_5_0 : Correction P5 A5_0 W5_0 A5_1 Z5_1 2 := by
  refine Correction.delete (z := Z5_0) (θ := (8314763996 / 55145336025)) (a := ⟨1, by decide⟩) projection_5_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A5_0]
  · norm_num [Z5_0]
  · norm_num [Z5_0, W5_0]
  · norm_num
  · norm_num
  · norm_num [mix, W5_0, Z5_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A5_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W5_0, Z5_0]
  · have htail := (correction_5_1).warm_congr (mix W5_0 Z5_0 (8314763996 / 55145336025)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A5_1] at hi) <;>
        norm_num [W5_1, mix, W5_0, Z5_0])
    simpa only [show A5_0 \ {⟨1, by decide⟩} = A5_1 by decide] using htail

theorem stage_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V5) (vector Y5)
      (realSet V6) (vector Y6) 2 ∧
    IsCorralAt (realSet V6) (vector Y6) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V5) (vector Y5) C y n →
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

def P6 : Fin 5 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, -128], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128]]
def A6_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W6_0 : Fin 5 → ℚ := ![(6356995 / 6747881), (270147 / 6747881), (1 / 129), (8827450 / 870476649), 0]
def Z6_0 : Fin 5 → ℚ := ![(185 / 202), (1 / 33), (-190779 / 6210490), (4405 / 95546), (16669 / 433290)]
def Q6_0 : Fin 7 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), 0, 0, 0]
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
def W6_1 : Fin 5 → ℚ := ![(271817110 / 290158883), (33142063 / 870476649), 0, (5045125 / 290158883), (1 / 129)]
def Z6_1 : Fin 5 → ℚ := ![(11877288980 / 12683366869), (1443884609 / 38050100607), 0, (220117835 / 12683366869), (313995553 / 38050100607)]
def Q6_1 : Fin 7 → ℚ := ![(10265133202 / 12683366869), (8652977424 / 12683366869), (5428665868 / 12683366869), (-1019957244 / 12683366869), (-3199363830 / 12683366869), (-1624292406 / 12683366869), (-818441910 / 12683366869)]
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

def V7 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128]}
def Y7 : Fin 7 → ℚ := ![(10265133202 / 12683366869), (8652977424 / 12683366869), (5428665868 / 12683366869), (-1019957244 / 12683366869), (-3199363830 / 12683366869), (-1624292406 / 12683366869), (-818441910 / 12683366869)]

theorem correction_6_1 : Correction P6 A6_1 W6_1 A6_1 Z6_1 1 := by
  apply Correction.accept projection_6_1
  intro i hi
  fin_cases i <;> (try norm_num [A6_1] at hi) <;> norm_num [Z6_1]

theorem correction_6_0 : Correction P6 A6_0 W6_0 A6_1 Z6_1 2 := by
  refine Correction.delete (z := Z6_0) (θ := (144430 / 716767)) (a := ⟨2, by decide⟩) projection_6_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A6_0]
  · norm_num [Z6_0]
  · norm_num [Z6_0, W6_0]
  · norm_num
  · norm_num
  · norm_num [mix, W6_0, Z6_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A6_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W6_0, Z6_0]
  · have htail := (correction_6_1).warm_congr (mix W6_0 Z6_0 (144430 / 716767)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A6_1] at hi) <;>
        norm_num [W6_1, mix, W6_0, Z6_0])
    simpa only [show A6_0 \ {⟨2, by decide⟩} = A6_1 by decide] using htail

theorem stage_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V6) (vector Y6)
      (realSet V7) (vector Y7) 2 ∧
    IsCorralAt (realSet V7) (vector Y7) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V6) (vector Y6) C y n →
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

def P7 : Fin 5 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128], ![-2, -4, -8, 1, 1, 1, 1]]
def A7_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W7_0 : Fin 5 → ℚ := ![(11877288980 / 12683366869), (1443884609 / 38050100607), (220117835 / 12683366869), (313995553 / 38050100607), 0]
def Z7_0 : Fin 5 → ℚ := ![(98 / 115), (540716147 / 17241950406), (89986769 / 5747316802), (134851699 / 17241950406), (61459139769 / 660941432230)]
def Q7_0 : Fin 7 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), (389323935 / 5747316802), (-200560815 / 5747316802), (-101823183 / 5747316802), (-51306255 / 5747316802)]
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

def V8 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128], ![-2, -4, -8, 1, 1, 1, 1]}
def Y8 : Fin 7 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), (389323935 / 5747316802), (-200560815 / 5747316802), (-101823183 / 5747316802), (-51306255 / 5747316802)]

theorem correction_7_0 : Correction P7 A7_0 W7_0 A7_0 Z7_0 1 := by
  apply Correction.accept projection_7_0
  intro i hi
  fin_cases i <;> (try norm_num [A7_0] at hi) <;> norm_num [Z7_0]

theorem stage_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V7) (vector Y7)
      (realSet V8) (vector Y8) 1 ∧
    IsCorralAt (realSet V8) (vector Y8) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V7) (vector Y7) C y n →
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

def P8 : Fin 6 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1]]
def A8_0 : Finset (Fin 6) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
def W8_0 : Fin 6 → ℚ := ![(98 / 115), (540716147 / 17241950406), (89986769 / 5747316802), (134851699 / 17241950406), (61459139769 / 660941432230), 0]
def Z8_0 : Fin 6 → ℚ := ![(29342123957276 / 34932908638699), (172323674467 / 6164630936241), (30369125953 / 2054876978747), (46840036739 / 6164630936241), (189802714458 / 2054876978747), (605935697602 / 34932908638699)]
def Q8_0 : Fin 7 → ℚ := ![(18160554594430 / 34932908638699), (6978985231584 / 34932908638699), (-584160718570 / 2054876978747), (-309261556890 / 2054876978747), (159316559610 / 2054876978747), (80883791802 / 2054876978747), (40755398970 / 2054876978747)]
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

def V9 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1]}
def Y9 : Fin 7 → ℚ := ![(18160554594430 / 34932908638699), (6978985231584 / 34932908638699), (-584160718570 / 2054876978747), (-309261556890 / 2054876978747), (159316559610 / 2054876978747), (80883791802 / 2054876978747), (40755398970 / 2054876978747)]

theorem correction_8_0 : Correction P8 A8_0 W8_0 A8_0 Z8_0 1 := by
  apply Correction.accept projection_8_0
  intro i hi
  fin_cases i <;> (try norm_num [A8_0] at hi) <;> norm_num [Z8_0]

theorem stage_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V8) (vector Y8)
      (realSet V9) (vector Y9) 1 ∧
    IsCorralAt (realSet V9) (vector Y9) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V8) (vector Y8) C y n →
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

def P9 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, -16, 1, 1, -128], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, -128]]
def A9_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W9_0 : Fin 7 → ℚ := ![(29342123957276 / 34932908638699), (172323674467 / 6164630936241), (30369125953 / 2054876978747), (46840036739 / 6164630936241), (189802714458 / 2054876978747), (605935697602 / 34932908638699), 0]
def Z9_0 : Fin 7 → ℚ := ![(13 / 17), (11351 / 18815940), (-269353 / 18815940), (-412969 / 18815940), (2761631 / 18815940), (592597 / 6271980), (558829 / 18815940)]
def Q9_0 : Fin 7 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0]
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
def W9_1 : Fin 7 → ℚ := ![(28517712297776 / 34752069952099), (128296879328 / 6132718226841), (44750752576 / 6132718226841), 0, (652261799335 / 6132718226841), (1292177335781 / 34752069952099), (46840036739 / 6132718226841)]
def Z9_1 : Fin 7 → ℚ := ![(28932577519976 / 35294586011899), (127654220168 / 6228456355041), (42679832296 / 6228456355041), 0, (665612948575 / 6228456355041), (1339466995341 / 35294586011899), (50383851299 / 6228456355041)]
def Q9_1 : Fin 7 → ℚ := ![(16208560536130 / 35294586011899), (3484543552284 / 35294586011899), (-431688884770 / 2076152118347), (-228541174290 / 2076152118347), (117733332210 / 2076152118347), (59772307122 / 2076152118347), (-90353487510 / 2076152118347)]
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

def V10 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, -128]}
def Y10 : Fin 7 → ℚ := ![(16208560536130 / 35294586011899), (3484543552284 / 35294586011899), (-431688884770 / 2076152118347), (-228541174290 / 2076152118347), (117733332210 / 2076152118347), (59772307122 / 2076152118347), (-90353487510 / 2076152118347)]

theorem correction_9_1 : Correction P9 A9_1 W9_1 A9_1 Z9_1 1 := by
  apply Correction.accept projection_9_1
  intro i hi
  fin_cases i <;> (try norm_num [A9_1] at hi) <;> norm_num [Z9_1]

theorem correction_9_0 : Correction P9 A9_0 W9_0 A9_1 Z9_1 2 := by
  refine Correction.delete (z := Z9_0) (θ := (293779773626273220 / 1142380264662443063)) (a := ⟨3, by decide⟩) projection_9_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A9_0]
  · norm_num [Z9_0]
  · norm_num [Z9_0, W9_0]
  · norm_num
  · norm_num
  · norm_num [mix, W9_0, Z9_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A9_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W9_0, Z9_0]
  · have htail := (correction_9_1).warm_congr (mix W9_0 Z9_0 (293779773626273220 / 1142380264662443063)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A9_1] at hi) <;>
        norm_num [W9_1, mix, W9_0, Z9_0])
    simpa only [show A9_0 \ {⟨3, by decide⟩} = A9_1 by decide] using htail

theorem stage_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V9) (vector Y9)
      (realSet V10) (vector Y10) 2 ∧
    IsCorralAt (realSet V10) (vector Y10) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V9) (vector Y9) C y n →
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

def P10 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, -16, 1, -64, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, -128], ![-2, -4, 1, 1, -32, -64, 1]]
def A10_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W10_0 : Fin 7 → ℚ := ![(28932577519976 / 35294586011899), (127654220168 / 6228456355041), (42679832296 / 6228456355041), (665612948575 / 6228456355041), (1339466995341 / 35294586011899), (50383851299 / 6228456355041), 0]
def Z10_0 : Fin 7 → ℚ := ![(13 / 17), (-2203 / 328185), (-7099 / 328185), (45767 / 328185), (28607 / 328185), (1 / 129), (412969 / 14111955)]
def Q10_0 : Fin 7 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0]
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
def W10_1 : Fin 7 → ℚ := ![(14984448752 / 18579500923), (45737632 / 3278735457), 0, (125363957 / 1092911819), (2775288103 / 55738502769), (48548398427 / 6062381859993), (42679832296 / 6062381859993)]
def Z10_1 : Fin 7 → ℚ := ![(15426317036 / 19157328679), (43950286 / 3380705061), 0, (129736391 / 1126901687), (2907642589 / 57471986037), (1 / 129), (1204410436 / 145370317623)]
def Q10_1 : Fin 7 → ℚ := ![(7964293750 / 19157328679), (502270464 / 19157328679), (-172576690 / 1126901687), (-91364130 / 1126901687), (47066370 / 1126901687), (-47790468 / 1126901687), 0]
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

def V11 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, -128], ![-2, -4, 1, 1, -32, -64, 1]}
def Y11 : Fin 7 → ℚ := ![(7964293750 / 19157328679), (502270464 / 19157328679), (-172576690 / 1126901687), (-91364130 / 1126901687), (47066370 / 1126901687), (-47790468 / 1126901687), 0]

theorem correction_10_1 : Correction P10 A10_1 W10_1 A10_1 Z10_1 1 := by
  apply Correction.accept projection_10_1
  intro i hi
  fin_cases i <;> (try norm_num [A10_1] at hi) <;> norm_num [Z10_1]

theorem correction_10_0 : Correction P10 A10_0 W10_0 A10_1 Z10_1 2 := by
  refine Correction.delete (z := Z10_0) (θ := (4668960254020920 / 19407564142166273)) (a := ⟨2, by decide⟩) projection_10_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A10_0]
  · norm_num [Z10_0]
  · norm_num [Z10_0, W10_0]
  · norm_num
  · norm_num
  · norm_num [mix, W10_0, Z10_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A10_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W10_0, Z10_0]
  · have htail := (correction_10_1).warm_congr (mix W10_0 Z10_0 (4668960254020920 / 19407564142166273)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A10_1] at hi) <;>
        norm_num [W10_1, mix, W10_0, Z10_0])
    simpa only [show A10_0 \ {⟨2, by decide⟩} = A10_1 by decide] using htail

theorem stage_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V10) (vector Y10)
      (realSet V11) (vector Y11) 2 ∧
    IsCorralAt (realSet V11) (vector Y11) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V10) (vector Y10) C y n →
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

def P11 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, -128], ![-2, -4, 1, 1, -32, -64, 1], ![-2, -4, 1, 1, -32, 1, -128]]
def A11_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W11_0 : Fin 7 → ℚ := ![(15426317036 / 19157328679), (43950286 / 3380705061), (129736391 / 1126901687), (2907642589 / 57471986037), (1 / 129), (1204410436 / 145370317623), 0]
def Z11_0 : Fin 7 → ℚ := ![(13 / 17), (-59 / 3366), (433 / 3366), (257 / 3366), (-232327 / 9407970), (5801 / 144738), (7099 / 218790)]
def Q11_0 : Fin 7 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0]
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

def A11_1 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W11_1 : Fin 7 → ℚ := ![(655353455198 / 823765133197), (829577423 / 145370317623), (17205303214 / 145370317623), (140237646902 / 2471295399591), 0, (769550737 / 48456772541), (1 / 129)]
def Z11_1 : Fin 7 → ℚ := ![(28318486980914 / 35602739414071), (35112456089 / 6282836367189), (743933267902 / 6282836367189), (6071640868886 / 106808218242213), 0, (33254336611 / 2094278789063), (49492232681 / 6282836367189)]
def Q11_1 : Fin 7 → ℚ := ![(13749982114600 / 35602739414071), (-818522751714 / 35602739414071), (-242858382910 / 2094278789063), (-128572085070 / 2094278789063), (66234104430 / 2094278789063), (-67253090652 / 2094278789063), (-33887216220 / 2094278789063)]
theorem point_11_1 : point P11 A11_1 Z11_1 = Q11_1 := by
  funext r
  fin_cases r <;> norm_num [point, P11, A11_1, Z11_1, Q11_1]
theorem projection_11_1 : Projection P11 A11_1 Z11_1 := by
  apply projection_of_point P11 A11_1 Z11_1 Q11_1
  · norm_num [A11_1, Z11_1]
  · exact point_11_1
  · intro i hi
    fin_cases i <;> (try norm_num [A11_1] at hi) <;>
      norm_num [P11, Q11_1, dot, Fin.sum_univ_succ]

def V12 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, -4, 1, 1, -32, 1, -128]}
def Y12 : Fin 7 → ℚ := ![(13749982114600 / 35602739414071), (-818522751714 / 35602739414071), (-242858382910 / 2094278789063), (-128572085070 / 2094278789063), (66234104430 / 2094278789063), (-67253090652 / 2094278789063), (-33887216220 / 2094278789063)]

theorem correction_11_1 : Correction P11 A11_1 W11_1 A11_1 Z11_1 1 := by
  apply Correction.accept projection_11_1
  intro i hi
  fin_cases i <;> (try norm_num [A11_1] at hi) <;> norm_num [Z11_1]

theorem correction_11_0 : Correction P11 A11_0 W11_0 A11_1 Z11_1 2 := by
  refine Correction.delete (z := Z11_0) (θ := (72930 / 305257)) (a := ⟨4, by decide⟩) projection_11_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A11_0]
  · norm_num [Z11_0]
  · norm_num [Z11_0, W11_0]
  · norm_num
  · norm_num
  · norm_num [mix, W11_0, Z11_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A11_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W11_0, Z11_0]
  · have htail := (correction_11_1).warm_congr (mix W11_0 Z11_0 (72930 / 305257)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A11_1] at hi) <;>
        norm_num [W11_1, mix, W11_0, Z11_0])
    simpa only [show A11_0 \ {⟨4, by decide⟩} = A11_1 by decide] using htail

theorem stage_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V11) (vector Y11)
      (realSet V12) (vector Y12) 2 ∧
    IsCorralAt (realSet V12) (vector Y12) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V11) (vector Y11) C y n →
      C = realSet V12 ∧ y = vector Y12 ∧ n = 2 := by
  have hinj : Function.Injective P11 := by decide
  apply stage P11 V11 V12 Y11 Y12 (P11 (⟨6, by decide⟩ : Fin 7)) W11_0 Z11_1 A11_1 2 hc hinj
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
  · exact point_11_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W11_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W11_0]
  · simpa only [show A11_0 = Finset.univ by decide] using correction_11_0

def P12 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, -4, 1, 1, -32, 1, -128], ![-2, 1, 1, 1, -32, 1, 1]]
def A12_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W12_0 : Fin 7 → ℚ := ![(28318486980914 / 35602739414071), (35112456089 / 6282836367189), (743933267902 / 6282836367189), (6071640868886 / 106808218242213), (33254336611 / 2094278789063), (49492232681 / 6282836367189), 0]
def Z12_0 : Fin 7 → ℚ := ![(1367015020889 / 1918600683204), (-7466397449 / 159883390267), (293002634327 / 1918600683204), (66572257069 / 639533561068), (121426017979 / 7994169513350), (7388871641 / 959300341602), (2613575964301 / 47965017080100)]
def Q12_0 : Fin 7 → ℚ := ![(87947898753 / 639533561068), (-263843696259 / 1598833902670), (29315966251 / 639533561068), (15520217427 / 639533561068), (-7995263523 / 639533561068), (20295668943 / 1598833902670), (2045299971 / 319766780534)]
theorem point_12_0 : point P12 A12_0 Z12_0 = Q12_0 := by
  funext r
  fin_cases r <;> norm_num [point, P12, A12_0, Z12_0, Q12_0]
theorem projection_12_0 : Projection P12 A12_0 Z12_0 := by
  apply projection_of_point P12 A12_0 Z12_0 Q12_0
  · norm_num [A12_0, Z12_0]
  · exact point_12_0
  · intro i hi
    fin_cases i <;> (try norm_num [A12_0] at hi) <;>
      norm_num [P12, Q12_0, dot, Fin.sum_univ_succ]

def A12_1 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W12_1 : Fin 7 → ℚ := ![(3224594307053 / 4099711178496), 0, (29439381379 / 241159481088), (84585602753 / 1366570392832), (15881336681 / 1004831171200), (947595763 / 120579740544), (35112456089 / 6028987027200)]
def Z12_1 : Fin 7 → ℚ := ![(1243460981 / 1584496612), 0, (193405483 / 1584496612), (98068571 / 1584496612), (303886051 / 19806207650), (6133083 / 792248306), (324613173 / 39612415300)]
def Q12_1 : Fin 7 → ℚ := ![(561389719 / 1584496612), (-139397271 / 3961241530), (-156152735 / 1584496612), (-82669095 / 1584496612), (-51035429 / 1584496612), (10722867 / 3961241530), (1080599 / 792248306)]
theorem point_12_1 : point P12 A12_1 Z12_1 = Q12_1 := by
  funext r
  fin_cases r <;> norm_num [point, P12, A12_1, Z12_1, Q12_1]
theorem projection_12_1 : Projection P12 A12_1 Z12_1 := by
  apply projection_of_point P12 A12_1 Z12_1 Q12_1
  · norm_num [A12_1, Z12_1]
  · exact point_12_1
  · intro i hi
    fin_cases i <;> (try norm_num [A12_1] at hi) <;>
      norm_num [P12, Q12_1, dot, Fin.sum_univ_succ]

def V13 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, -4, 1, 1, -32, 1, -128], ![-2, 1, 1, 1, -32, 1, 1]}
def Y13 : Fin 7 → ℚ := ![(561389719 / 1584496612), (-139397271 / 3961241530), (-156152735 / 1584496612), (-82669095 / 1584496612), (-51035429 / 1584496612), (10722867 / 3961241530), (1080599 / 792248306)]

theorem correction_12_1 : Correction P12 A12_1 W12_1 A12_1 Z12_1 1 := by
  apply Correction.accept projection_12_1
  intro i hi
  fin_cases i <;> (try norm_num [A12_1] at hi) <;> norm_num [Z12_1]

theorem correction_12_0 : Correction P12 A12_0 W12_0 A12_1 Z12_1 2 := by
  refine Correction.delete (z := Z12_0) (θ := (5613898520110487485763 / 52524051944574864386624)) (a := ⟨1, by decide⟩) projection_12_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A12_0]
  · norm_num [Z12_0]
  · norm_num [Z12_0, W12_0]
  · norm_num
  · norm_num
  · norm_num [mix, W12_0, Z12_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A12_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W12_0, Z12_0]
  · have htail := (correction_12_1).warm_congr (mix W12_0 Z12_0 (5613898520110487485763 / 52524051944574864386624)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A12_1] at hi) <;>
        norm_num [W12_1, mix, W12_0, Z12_0])
    simpa only [show A12_0 \ {⟨1, by decide⟩} = A12_1 by decide] using htail

theorem stage_12 (hc : IsCorralAt (realSet V12) (vector Y12)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V12) (vector Y12)
      (realSet V13) (vector Y13) 2 ∧
    IsCorralAt (realSet V13) (vector Y13) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V12) (vector Y12) C y n →
      C = realSet V13 ∧ y = vector Y13 ∧ n = 2 := by
  have hinj : Function.Injective P12 := by decide
  apply stage P12 V12 V13 Y12 Y13 (P12 (⟨6, by decide⟩ : Fin 7)) W12_0 Z12_1 A12_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y12, P12]
  · norm_num [dot, P12, Y12, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W12_0]
  · norm_num [W12_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P12, W12_0, Y12, Fin.sum_univ_succ]
  · exact point_12_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W12_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W12_0]
  · simpa only [show A12_0 = Finset.univ by decide] using correction_12_0

def P13 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, -4, 1, 1, -32, 1, -128], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128]]
def A13_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W13_0 : Fin 7 → ℚ := ![(1243460981 / 1584496612), (193405483 / 1584496612), (98068571 / 1584496612), (303886051 / 19806207650), (6133083 / 792248306), (324613173 / 39612415300), 0]
def Z13_0 : Fin 7 → ℚ := ![(236586089856 / 310112773001), (39431014976 / 310112773001), (19636035976 / 310112773001), (-321907744 / 7752819325025), (-2403583456 / 310112773001), (301511578619 / 7752819325025), (4815628814 / 310112773001)]
def Q13_0 : Fin 7 → ℚ := ![(89532723566 / 310112773001), (134299085349 / 1550563865005), (-44766361783 / 310112773001), (-23699838591 / 310112773001), (-8139338506 / 310112773001), (-10330698873 / 1550563865005), (-1041078181 / 310112773001)]
theorem point_13_0 : point P13 A13_0 Z13_0 = Q13_0 := by
  funext r
  fin_cases r <;> norm_num [point, P13, A13_0, Z13_0, Q13_0]
theorem projection_13_0 : Projection P13 A13_0 Z13_0 := by
  apply projection_of_point P13 A13_0 Z13_0 Q13_0
  · norm_num [A13_0, Z13_0]
  · exact point_13_0
  · intro i hi
    fin_cases i <;> (try norm_num [A13_0] at hi) <;>
      norm_num [P13, Q13_0, dot, Fin.sum_univ_succ]

def A13_1 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W13_1 : Fin 7 → ℚ := ![(35474542352 / 45842107393), (5712125104 / 45842107393), (2869961912 / 45842107393), (8773431488 / 1146052684825), 0, (26970548787 / 1146052684825), (355718814 / 45842107393)]
def Z13_1 : Fin 7 → ℚ := ![(8895787292 / 11496341961), (1432556560 / 11496341961), (26657416 / 425790443), (2188070156 / 287408549025), 0, (2258578073 / 95802849675), (89695702 / 11496341961)]
def Q13_1 : Fin 7 → ℚ := ![(1231559318 / 3832113987), (12700597 / 491296665), (-155185231 / 1277371329), (-27385629 / 425790443), (-111959938 / 3832113987), (-976969 / 491296665), (-24801199 / 3832113987)]
theorem point_13_1 : point P13 A13_1 Z13_1 = Q13_1 := by
  funext r
  fin_cases r <;> norm_num [point, P13, A13_1, Z13_1, Q13_1]
theorem projection_13_1 : Projection P13 A13_1 Z13_1 := by
  apply projection_of_point P13 A13_1 Z13_1 Q13_1
  · norm_num [A13_1, Z13_1]
  · exact point_13_1
  · intro i hi
    fin_cases i <;> (try norm_num [A13_1] at hi) <;>
      norm_num [P13, Q13_1, dot, Fin.sum_univ_succ]

def V14 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128]}
def Y14 : Fin 7 → ℚ := ![(1231559318 / 3832113987), (12700597 / 491296665), (-155185231 / 1277371329), (-27385629 / 425790443), (-111959938 / 3832113987), (-976969 / 491296665), (-24801199 / 3832113987)]

theorem correction_13_1 : Correction P13 A13_1 W13_1 A13_1 Z13_1 1 := by
  apply Correction.accept projection_13_1
  intro i hi
  fin_cases i <;> (try norm_num [A13_1] at hi) <;> norm_num [Z13_1]

theorem correction_13_0 : Correction P13 A13_0 W13_0 A13_1 Z13_1 2 := by
  refine Correction.delete (z := Z13_0) (θ := (1901947376175292083 / 3806182297520917619)) (a := ⟨4, by decide⟩) projection_13_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A13_0]
  · norm_num [Z13_0]
  · norm_num [Z13_0, W13_0]
  · norm_num
  · norm_num
  · norm_num [mix, W13_0, Z13_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A13_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W13_0, Z13_0]
  · have htail := (correction_13_1).warm_congr (mix W13_0 Z13_0 (1901947376175292083 / 3806182297520917619)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A13_1] at hi) <;>
        norm_num [W13_1, mix, W13_0, Z13_0])
    simpa only [show A13_0 \ {⟨4, by decide⟩} = A13_1 by decide] using htail

theorem stage_13 (hc : IsCorralAt (realSet V13) (vector Y13)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V13) (vector Y13)
      (realSet V14) (vector Y14) 2 ∧
    IsCorralAt (realSet V14) (vector Y14) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V13) (vector Y13) C y n →
      C = realSet V14 ∧ y = vector Y14 ∧ n = 2 := by
  have hinj : Function.Injective P13 := by decide
  apply stage P13 V13 V14 Y13 Y14 (P13 (⟨6, by decide⟩ : Fin 7)) W13_0 Z13_1 A13_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y13, P13]
  · norm_num [dot, P13, Y13, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W13_0]
  · norm_num [W13_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P13, W13_0, Y13, Fin.sum_univ_succ]
  · exact point_13_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W13_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W13_0]
  · simpa only [show A13_0 = Finset.univ by decide] using correction_13_0

def P14 : Fin 7 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128], ![-2, -4, 1, 1, 1, 1, 1]]
def A14_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W14_0 : Fin 7 → ℚ := ![(8895787292 / 11496341961), (1432556560 / 11496341961), (26657416 / 425790443), (2188070156 / 287408549025), (2258578073 / 95802849675), (89695702 / 11496341961), 0]
def Z14_0 : Fin 7 → ℚ := ![(48111103 / 64870866), (1 / 9), (1 / 17), (11987911 / 1621771650), (6360269 / 270295275), (254068 / 32435433), (9128543 / 183800787)]
def Q14_0 : Fin 7 → ℚ := ![(4863859 / 21623622), (-4863859 / 36039370), 0, 0, (-442169 / 21623622), (374143 / 36039370), (-113113 / 10811811)]
theorem point_14_0 : point P14 A14_0 Z14_0 = Q14_0 := by
  funext r
  fin_cases r <;> norm_num [point, P14, A14_0, Z14_0, Q14_0]
theorem projection_14_0 : Projection P14 A14_0 Z14_0 := by
  apply projection_of_point P14 A14_0 Z14_0 Q14_0
  · norm_num [A14_0, Z14_0]
  · exact point_14_0
  · intro i hi
    fin_cases i <;> (try norm_num [A14_0] at hi) <;>
      norm_num [P14, Q14_0, dot, Fin.sum_univ_succ]

def V15 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128], ![-2, -4, 1, 1, 1, 1, 1]}
def Y15 : Fin 7 → ℚ := ![(4863859 / 21623622), (-4863859 / 36039370), 0, 0, (-442169 / 21623622), (374143 / 36039370), (-113113 / 10811811)]

theorem correction_14_0 : Correction P14 A14_0 W14_0 A14_0 Z14_0 1 := by
  apply Correction.accept projection_14_0
  intro i hi
  fin_cases i <;> (try norm_num [A14_0] at hi) <;> norm_num [Z14_0]

theorem stage_14 (hc : IsCorralAt (realSet V14) (vector Y14)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V14) (vector Y14)
      (realSet V15) (vector Y15) 1 ∧
    IsCorralAt (realSet V15) (vector Y15) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V14) (vector Y14) C y n →
      C = realSet V15 ∧ y = vector Y15 ∧ n = 1 := by
  have hinj : Function.Injective P14 := by decide
  apply stage P14 V14 V15 Y14 Y15 (P14 (⟨6, by decide⟩ : Fin 7)) W14_0 Z14_0 A14_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y14, P14]
  · norm_num [dot, P14, Y14, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W14_0]
  · norm_num [W14_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P14, W14_0, Y14, Fin.sum_univ_succ]
  · exact point_14_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W14_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W14_0]
  · simpa only [show A14_0 = Finset.univ by decide] using correction_14_0

def P15 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, -4, 1, 1, -32, -64, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1]]
def A15_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W15_0 : Fin 8 → ℚ := ![(48111103 / 64870866), (1 / 9), (1 / 17), (11987911 / 1621771650), (6360269 / 270295275), (254068 / 32435433), (9128543 / 183800787), 0]
def Z15_0 : Fin 8 → ℚ := ![(2 / 3), (16507 / 276705), (3851 / 522665), (-94 / 2145), (53 / 715), (1 / 129), (831661 / 4703985), (1582 / 30745)]
def Q15_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_15_0 : point P15 A15_0 Z15_0 = Q15_0 := by
  funext r
  fin_cases r <;> norm_num [point, P15, A15_0, Z15_0, Q15_0]
theorem projection_15_0 : Projection P15 A15_0 Z15_0 := by
  apply projection_of_point P15 A15_0 Z15_0 Q15_0
  · norm_num [A15_0, Z15_0]
  · exact point_15_0
  · intro i hi
    fin_cases i <;> (try norm_num [A15_0] at hi) <;>
      norm_num [P15, Q15_0, dot, Fin.sum_univ_succ]

def A15_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W15_1 : Fin 8 → ℚ := ![(255204 / 349201), (3012580847 / 29055269205), (2820774271 / 54882175165), 0, (10767 / 349201), (5050021 / 645672649), (33595176881 / 493939576485), (23975822 / 3228363245)]
def Z15_1 : Fin 8 → ℚ := ![(25593 / 35029), (35023246 / 338905575), (98048594 / 1920464925), 0, (1080 / 35029), (1 / 129), (395390368 / 5761394775), (877643 / 112968525)]
def Q15_1 : Fin 7 → ℚ := ![(6721 / 35029), (-20163 / 175145), 0, 0, (-611 / 35029), (-1551 / 175145), 0]
theorem point_15_1 : point P15 A15_1 Z15_1 = Q15_1 := by
  funext r
  fin_cases r <;> norm_num [point, P15, A15_1, Z15_1, Q15_1]
theorem projection_15_1 : Projection P15 A15_1 Z15_1 := by
  apply projection_of_point P15 A15_1 Z15_1 Q15_1
  · norm_num [A15_1, Z15_1]
  · exact point_15_1
  · intro i hi
    fin_cases i <;> (try norm_num [A15_1] at hi) <;>
      norm_num [P15, Q15_1, dot, Fin.sum_univ_succ]

def V16 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1]}
def Y16 : Fin 7 → ℚ := ![(6721 / 35029), (-20163 / 175145), 0, 0, (-611 / 35029), (-1551 / 175145), 0]

theorem correction_15_1 : Correction P15 A15_1 W15_1 A15_1 Z15_1 1 := by
  apply Correction.accept projection_15_1
  intro i hi
  fin_cases i <;> (try norm_num [A15_1] at hi) <;> norm_num [Z15_1]

theorem correction_15_0 : Correction P15 A15_0 W15_0 A15_1 Z15_1 2 := by
  refine Correction.delete (z := Z15_0) (θ := (1714271273 / 11877373613)) (a := ⟨3, by decide⟩) projection_15_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A15_0]
  · norm_num [Z15_0]
  · norm_num [Z15_0, W15_0]
  · norm_num
  · norm_num
  · norm_num [mix, W15_0, Z15_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A15_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W15_0, Z15_0]
  · have htail := (correction_15_1).warm_congr (mix W15_0 Z15_0 (1714271273 / 11877373613)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A15_1] at hi) <;>
        norm_num [W15_1, mix, W15_0, Z15_0])
    simpa only [show A15_0 \ {⟨3, by decide⟩} = A15_1 by decide] using htail

theorem stage_15 (hc : IsCorralAt (realSet V15) (vector Y15)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V15) (vector Y15)
      (realSet V16) (vector Y16) 2 ∧
    IsCorralAt (realSet V16) (vector Y16) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V15) (vector Y15) C y n →
      C = realSet V16 ∧ y = vector Y16 ∧ n = 2 := by
  have hinj : Function.Injective P15 := by decide
  apply stage P15 V15 V16 Y15 Y16 (P15 (⟨7, by decide⟩ : Fin 8)) W15_0 Z15_1 A15_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y15, P15]
  · norm_num [dot, P15, Y15, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W15_0]
  · norm_num [W15_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P15, W15_0, Y15, Fin.sum_univ_succ]
  · exact point_15_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W15_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W15_0]
  · simpa only [show A15_0 = Finset.univ by decide] using correction_15_0

def P16 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, 1, 1, 1, 1, -64, -128], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, -128]]
def A16_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W16_0 : Fin 8 → ℚ := ![(25593 / 35029), (35023246 / 338905575), (98048594 / 1920464925), (1080 / 35029), (1 / 129), (395390368 / 5761394775), (877643 / 112968525), 0]
def Z16_0 : Fin 8 → ℚ := ![(2 / 3), (-19871 / 276705), (-64863 / 522665), (1 / 33), (-7369 / 92235), (1862371 / 4703985), (676 / 7095), (188 / 2145)]
def Q16_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_16_0 : point P16 A16_0 Z16_0 = Q16_0 := by
  funext r
  fin_cases r <;> norm_num [point, P16, A16_0, Z16_0, Q16_0]
theorem projection_16_0 : Projection P16 A16_0 Z16_0 := by
  apply projection_of_point P16 A16_0 Z16_0 Q16_0
  · norm_num [A16_0, Z16_0]
  · exact point_16_0
  · intro i hi
    fin_cases i <;> (try norm_num [A16_0] at hi) <;>
      norm_num [P16, Q16_0, dot, Fin.sum_univ_succ]

def A16_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W16_1 : Fin 8 → ℚ := ![(13103743 / 18074964), (119091919 / 1355622300), (273188341 / 7681859700), (556435 / 18074964), 0, (2248667227 / 23045579100), (2336009 / 150624700), (1 / 129)]
def Z16_1 : Fin 8 → ℚ := ![(563665439 / 777530187), (1707046139 / 19438254675), (11741335763 / 330450329475), (23936000 / 777530187), 0, (1536270422 / 15735729975), (33495904 / 2159806075), (6051872 / 777530187)]
def Q16_1 : Fin 7 → ℚ := ![(45311981 / 259176729), (-45311981 / 431961215), 0, 0, (-4119271 / 259176729), (-3485537 / 431961215), (-1053767 / 259176729)]
theorem point_16_1 : point P16 A16_1 Z16_1 = Q16_1 := by
  funext r
  fin_cases r <;> norm_num [point, P16, A16_1, Z16_1, Q16_1]
theorem projection_16_1 : Projection P16 A16_1 Z16_1 := by
  apply projection_of_point P16 A16_1 Z16_1 Q16_1
  · norm_num [A16_1, Z16_1]
  · exact point_16_1
  · intro i hi
    fin_cases i <;> (try norm_num [A16_1] at hi) <;>
      norm_num [P16, Q16_1, dot, Fin.sum_univ_succ]

def V17 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, -128]}
def Y17 : Fin 7 → ℚ := ![(45311981 / 259176729), (-45311981 / 431961215), 0, 0, (-4119271 / 259176729), (-3485537 / 431961215), (-1053767 / 259176729)]

theorem correction_16_1 : Correction P16 A16_1 W16_1 A16_1 Z16_1 1 := by
  apply Correction.accept projection_16_1
  intro i hi
  fin_cases i <;> (try norm_num [A16_1] at hi) <;> norm_num [Z16_1]

theorem correction_16_0 : Correction P16 A16_0 W16_0 A16_1 Z16_1 2 := by
  refine Correction.delete (z := Z16_0) (θ := (715 / 8084)) (a := ⟨4, by decide⟩) projection_16_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A16_0]
  · norm_num [Z16_0]
  · norm_num [Z16_0, W16_0]
  · norm_num
  · norm_num
  · norm_num [mix, W16_0, Z16_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A16_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W16_0, Z16_0]
  · have htail := (correction_16_1).warm_congr (mix W16_0 Z16_0 (715 / 8084)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A16_1] at hi) <;>
        norm_num [W16_1, mix, W16_0, Z16_0])
    simpa only [show A16_0 \ {⟨4, by decide⟩} = A16_1 by decide] using htail

theorem stage_16 (hc : IsCorralAt (realSet V16) (vector Y16)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V16) (vector Y16)
      (realSet V17) (vector Y17) 2 ∧
    IsCorralAt (realSet V17) (vector Y17) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V16) (vector Y16) C y n →
      C = realSet V17 ∧ y = vector Y17 ∧ n = 2 := by
  have hinj : Function.Injective P16 := by decide
  apply stage P16 V16 V17 Y16 Y17 (P16 (⟨7, by decide⟩ : Fin 8)) W16_0 Z16_1 A16_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y16, P16]
  · norm_num [dot, P16, Y16, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W16_0]
  · norm_num [W16_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P16, W16_0, Y16, Fin.sum_univ_succ]
  · exact point_16_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W16_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W16_0]
  · simpa only [show A16_0 = Finset.univ by decide] using correction_16_0

def P17 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, -128], ![-2, 1, -8, -16, 1, 1, 1]]
def A17_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W17_0 : Fin 8 → ℚ := ![(563665439 / 777530187), (1707046139 / 19438254675), (11741335763 / 330450329475), (23936000 / 777530187), (1536270422 / 15735729975), (33495904 / 2159806075), (6051872 / 777530187), 0]
def Z17_0 : Fin 8 → ℚ := ![(2 / 3), (4 / 495), (-124 / 2805), (1 / 33), (1987 / 8415), (1 / 65), (1 / 129), (7369 / 92235)]
def Q17_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_17_0 : point P17 A17_0 Z17_0 = Q17_0 := by
  funext r
  fin_cases r <;> norm_num [point, P17, A17_0, Z17_0, Q17_0]
theorem projection_17_0 : Projection P17 A17_0 Z17_0 := by
  apply projection_of_point P17 A17_0 Z17_0 Q17_0
  · norm_num [A17_0, Z17_0]
  · exact point_17_0
  · intro i hi
    fin_cases i <;> (try norm_num [A17_0] at hi) <;>
      norm_num [P17, Q17_0, dot, Fin.sum_univ_succ]

def A17_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W17_1 : Fin 8 → ℚ := ![(49182 / 70363), (8 / 153), 0, (2151 / 70363), (100907 / 633267), (918811 / 59456735), (3032429 / 390303561), (11741335763 / 329806509045)]
def Z17_1 : Fin 8 → ℚ := ![(213561 / 305849), (141221 / 2752641), 0, (9348 / 305849), (440611 / 2752641), (1 / 65), (1 / 129), (94043714 / 2564543865)]
def Q17_1 : Fin 7 → ℚ := ![(28985 / 305849), (-17391 / 305849), 0, (-5115 / 305849), (-2635 / 305849), 0, 0]
theorem point_17_1 : point P17 A17_1 Z17_1 = Q17_1 := by
  funext r
  fin_cases r <;> norm_num [point, P17, A17_1, Z17_1, Q17_1]
theorem projection_17_1 : Projection P17 A17_1 Z17_1 := by
  apply projection_of_point P17 A17_1 Z17_1 Q17_1
  · norm_num [A17_1, Z17_1]
  · exact point_17_1
  · intro i hi
    fin_cases i <;> (try norm_num [A17_1] at hi) <;>
      norm_num [P17, Q17_1, dot, Fin.sum_univ_succ]

def V18 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, -128], ![-2, 1, -8, -16, 1, 1, 1]}
def Y18 : Fin 7 → ℚ := ![(28985 / 305849), (-17391 / 305849), 0, (-5115 / 305849), (-2635 / 305849), 0, 0]

theorem correction_17_1 : Correction P17 A17_1 W17_1 A17_1 Z17_1 1 := by
  apply Correction.accept projection_17_1
  intro i hi
  fin_cases i <;> (try norm_num [A17_1] at hi) <;> norm_num [Z17_1]

theorem correction_17_0 : Correction P17 A17_0 W17_0 A17_1 Z17_1 2 := by
  refine Correction.delete (z := Z17_0) (θ := (129154693393 / 289844265373)) (a := ⟨2, by decide⟩) projection_17_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A17_0]
  · norm_num [Z17_0]
  · norm_num [Z17_0, W17_0]
  · norm_num
  · norm_num
  · norm_num [mix, W17_0, Z17_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A17_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W17_0, Z17_0]
  · have htail := (correction_17_1).warm_congr (mix W17_0 Z17_0 (129154693393 / 289844265373)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A17_1] at hi) <;>
        norm_num [W17_1, mix, W17_0, Z17_0])
    simpa only [show A17_0 \ {⟨2, by decide⟩} = A17_1 by decide] using htail

theorem stage_17 (hc : IsCorralAt (realSet V17) (vector Y17)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V17) (vector Y17)
      (realSet V18) (vector Y18) 2 ∧
    IsCorralAt (realSet V18) (vector Y18) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V17) (vector Y17) C y n →
      C = realSet V18 ∧ y = vector Y18 ∧ n = 2 := by
  have hinj : Function.Injective P17 := by decide
  apply stage P17 V17 V18 Y17 Y18 (P17 (⟨7, by decide⟩ : Fin 8)) W17_0 Z17_1 A17_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y17, P17]
  · norm_num [dot, P17, Y17, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W17_0]
  · norm_num [W17_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P17, W17_0, Y17, Fin.sum_univ_succ]
  · exact point_17_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W17_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W17_0]
  · simpa only [show A17_0 = Finset.univ by decide] using correction_17_0

def P18 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, -128], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, -128]]
def A18_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W18_0 : Fin 8 → ℚ := ![(213561 / 305849), (141221 / 2752641), (9348 / 305849), (440611 / 2752641), (1 / 65), (1 / 129), (94043714 / 2564543865), 0]
def Z18_0 : Fin 8 → ℚ := ![(2 / 3), (4 / 495), (1 / 33), (19 / 99), (-1051 / 36465), (-4397 / 120615), (64863 / 522665), (124 / 2805)]
def Q18_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_18_0 : point P18 A18_0 Z18_0 = Q18_0 := by
  funext r
  fin_cases r <;> norm_num [point, P18, A18_0, Z18_0, Q18_0]
theorem projection_18_0 : Projection P18 A18_0 Z18_0 := by
  apply projection_of_point P18 A18_0 Z18_0 Q18_0
  · norm_num [A18_0, Z18_0]
  · exact point_18_0
  · intro i hi
    fin_cases i <;> (try norm_num [A18_0] at hi) <;>
      norm_num [P18, Q18_0, dot, Fin.sum_univ_succ]

def A18_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W18_1 : Fin 8 → ℚ := ![(109323251 / 157818084), (20701499 / 473454252), (4816343 / 157818084), (39214721 / 236727126), (64 / 8385), 0, (533446711 / 10258175460), (1 / 129)]
def Z18_1 : Fin 8 → ℚ := ![(4702648243 / 6788800287), (296742679 / 6788800287), (207182224 / 6788800287), (1124658677 / 6788800287), (3361872367 / 441272018655), 0, (22953149873 / 441272018655), (52721968 / 6788800287)]
def Q18_1 : Fin 7 → ℚ := ![(176781385 / 2262933429), (-35356277 / 754311143), 0, (-10398905 / 754311143), (-16071035 / 2262933429), 0, (-4111195 / 2262933429)]
theorem point_18_1 : point P18 A18_1 Z18_1 = Q18_1 := by
  funext r
  fin_cases r <;> norm_num [point, P18, A18_1, Z18_1, Q18_1]
theorem projection_18_1 : Projection P18 A18_1 Z18_1 := by
  apply projection_of_point P18 A18_1 Z18_1 Q18_1
  · norm_num [A18_1, Z18_1]
  · exact point_18_1
  · intro i hi
    fin_cases i <;> (try norm_num [A18_1] at hi) <;>
      norm_num [P18, Q18_1, dot, Fin.sum_univ_succ]

def V19 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, -128]}
def Y19 : Fin 7 → ℚ := ![(176781385 / 2262933429), (-35356277 / 754311143), 0, (-10398905 / 754311143), (-16071035 / 2262933429), 0, (-4111195 / 2262933429)]

theorem correction_18_1 : Correction P18 A18_1 W18_1 A18_1 Z18_1 1 := by
  apply Correction.accept projection_18_1
  intro i hi
  fin_cases i <;> (try norm_num [A18_1] at hi) <;> norm_num [Z18_1]

theorem correction_18_0 : Correction P18 A18_0 W18_0 A18_1 Z18_1 2 := by
  refine Correction.delete (z := Z18_0) (θ := (935 / 5332)) (a := ⟨5, by decide⟩) projection_18_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A18_0]
  · norm_num [Z18_0]
  · norm_num [Z18_0, W18_0]
  · norm_num
  · norm_num
  · norm_num [mix, W18_0, Z18_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A18_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W18_0, Z18_0]
  · have htail := (correction_18_1).warm_congr (mix W18_0 Z18_0 (935 / 5332)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A18_1] at hi) <;>
        norm_num [W18_1, mix, W18_0, Z18_0])
    simpa only [show A18_0 \ {⟨5, by decide⟩} = A18_1 by decide] using htail

theorem stage_18 (hc : IsCorralAt (realSet V18) (vector Y18)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V18) (vector Y18)
      (realSet V19) (vector Y19) 2 ∧
    IsCorralAt (realSet V19) (vector Y19) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V18) (vector Y18) C y n →
      C = realSet V19 ∧ y = vector Y19 ∧ n = 2 := by
  have hinj : Function.Injective P18 := by decide
  apply stage P18 V18 V19 Y18 Y19 (P18 (⟨7, by decide⟩ : Fin 8)) W18_0 Z18_1 A18_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y18, P18]
  · norm_num [dot, P18, Y18, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W18_0]
  · norm_num [W18_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P18, W18_0, Y18, Fin.sum_univ_succ]
  · exact point_18_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W18_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W18_0]
  · simpa only [show A18_0 = Finset.univ by decide] using correction_18_0

def P19 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, -64, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, -128], ![-2, 1, -8, 1, 1, -64, 1]]
def A19_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W19_0 : Fin 8 → ℚ := ![(4702648243 / 6788800287), (296742679 / 6788800287), (207182224 / 6788800287), (1124658677 / 6788800287), (3361872367 / 441272018655), (22953149873 / 441272018655), (52721968 / 6788800287), 0]
def Z19_0 : Fin 8 → ℚ := ![(2 / 3), (4 / 495), (1 / 33), (19 / 99), (-1051 / 36465), (188 / 2145), (1 / 129), (4397 / 120615)]
def Q19_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_19_0 : point P19 A19_0 Z19_0 = Q19_0 := by
  funext r
  fin_cases r <;> norm_num [point, P19, A19_0, Z19_0, Q19_0]
theorem projection_19_0 : Projection P19 A19_0 Z19_0 := by
  apply projection_of_point P19 A19_0 Z19_0 Q19_0
  · norm_num [A19_0, Z19_0]
  · exact point_19_0
  · intro i hi
    fin_cases i <;> (try norm_num [A19_0] at hi) <;>
      norm_num [P19, Q19_0, dot, Fin.sum_univ_succ]

def A19_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W19_1 : Fin 8 → ℚ := ![(10930327 / 15904148), (25951921 / 715686660), (484651 / 15904148), (12249191 / 71568666), 0, (945739 / 15904148), (684861049 / 88220308956), (3361872367 / 441101544780)]
def Z19_1 : Fin 8 → ℚ := ![(28460813 / 41413729), (337489417 / 9318089025), (1262000 / 41413729), (63804515 / 372723561), 0, (2462624 / 41413729), (1 / 129), (1025265623 / 133559276025)]
def Q19_1 : Fin 7 → ℚ := ![(2554981 / 41413729), (-7664943 / 207068645), 0, (-450879 / 41413729), (-232271 / 41413729), (-589611 / 207068645), 0]
theorem point_19_1 : point P19 A19_1 Z19_1 = Q19_1 := by
  funext r
  fin_cases r <;> norm_num [point, P19, A19_1, Z19_1, Q19_1]
theorem projection_19_1 : Projection P19 A19_1 Z19_1 := by
  apply projection_of_point P19 A19_1 Z19_1 Q19_1
  · norm_num [A19_1, Z19_1]
  · exact point_19_1
  · intro i hi
    fin_cases i <;> (try norm_num [A19_1] at hi) <;>
      norm_num [P19, Q19_1, dot, Fin.sum_univ_succ]

def V20 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, -128], ![-2, 1, -8, 1, 1, -64, 1]}
def Y20 : Fin 7 → ℚ := ![(2554981 / 41413729), (-7664943 / 207068645), 0, (-450879 / 41413729), (-232271 / 41413729), (-589611 / 207068645), 0]

theorem correction_19_1 : Correction P19 A19_1 W19_1 A19_1 Z19_1 1 := by
  apply Correction.accept projection_19_1
  intro i hi
  fin_cases i <;> (try norm_num [A19_1] at hi) <;> norm_num [Z19_1]

theorem correction_19_0 : Correction P19 A19_0 W19_0 A19_1 Z19_1 2 := by
  refine Correction.delete (z := Z19_0) (θ := (628670132629 / 3007013166508)) (a := ⟨4, by decide⟩) projection_19_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A19_0]
  · norm_num [Z19_0]
  · norm_num [Z19_0, W19_0]
  · norm_num
  · norm_num
  · norm_num [mix, W19_0, Z19_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A19_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W19_0, Z19_0]
  · have htail := (correction_19_1).warm_congr (mix W19_0 Z19_0 (628670132629 / 3007013166508)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A19_1] at hi) <;>
        norm_num [W19_1, mix, W19_0, Z19_0])
    simpa only [show A19_0 \ {⟨4, by decide⟩} = A19_1 by decide] using htail

theorem stage_19 (hc : IsCorralAt (realSet V19) (vector Y19)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V19) (vector Y19)
      (realSet V20) (vector Y20) 2 ∧
    IsCorralAt (realSet V20) (vector Y20) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V19) (vector Y19) C y n →
      C = realSet V20 ∧ y = vector Y20 ∧ n = 2 := by
  have hinj : Function.Injective P19 := by decide
  apply stage P19 V19 V20 Y19 Y20 (P19 (⟨7, by decide⟩ : Fin 8)) W19_0 Z19_1 A19_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y19, P19]
  · norm_num [dot, P19, Y19, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W19_0]
  · norm_num [W19_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P19, W19_0, Y19, Fin.sum_univ_succ]
  · exact point_19_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W19_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W19_0]
  · simpa only [show A19_0 = Finset.univ by decide] using correction_19_0

def P20 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, -128], ![-2, 1, -8, 1, 1, -64, 1], ![-2, 1, -8, 1, 1, 1, -128]]
def A20_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W20_0 : Fin 8 → ℚ := ![(28460813 / 41413729), (337489417 / 9318089025), (1262000 / 41413729), (63804515 / 372723561), (2462624 / 41413729), (1 / 129), (1025265623 / 133559276025), 0]
def Z20_0 : Fin 8 → ℚ := ![(2 / 3), (4 / 495), (1 / 33), (19 / 99), (1 / 17), (-33038 / 1567995), (4397 / 120615), (1051 / 36465)]
def Q20_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_20_0 : point P20 A20_0 Z20_0 = Q20_0 := by
  funext r
  fin_cases r <;> norm_num [point, P20, A20_0, Z20_0, Q20_0]
theorem projection_20_0 : Projection P20 A20_0 Z20_0 := by
  apply projection_of_point P20 A20_0 Z20_0 Q20_0
  · norm_num [A20_0, Z20_0]
  · exact point_20_0
  · intro i hi
    fin_cases i <;> (try norm_num [A20_0] at hi) <;>
      norm_num [P20, Q20_0, dot, Fin.sum_univ_succ]

def A20_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W20_1 : Fin 8 → ℚ := ![(3641896072 / 5342371041), (11479751446 / 400677828075), (162553795 / 5342371041), (2832973175 / 16027113123), (105586097 / 1780790347), 0, (686345081 / 44519758675), (1 / 129)]
def Z20_1 : Fin 8 → ℚ := ![(78330314353 / 114905300589), (82280506213 / 2872632514725), (3496249720 / 114905300589), (20311480895 / 114905300589), (756990056 / 12767255621), 0, (4920700568 / 319181390525), (891672664 / 114905300589)]
def Q20_1 : Fin 7 → ℚ := ![(1726780627 / 38301766863), (-1726780627 / 63836278105), 0, (-101575331 / 12767255621), (-156980057 / 38301766863), (-132829279 / 63836278105), (-40157689 / 38301766863)]
theorem point_20_1 : point P20 A20_1 Z20_1 = Q20_1 := by
  funext r
  fin_cases r <;> norm_num [point, P20, A20_1, Z20_1, Q20_1]
theorem projection_20_1 : Projection P20 A20_1 Z20_1 := by
  apply projection_of_point P20 A20_1 Z20_1 Q20_1
  · norm_num [A20_1, Z20_1]
  · exact point_20_1
  · intro i hi
    fin_cases i <;> (try norm_num [A20_1] at hi) <;>
      norm_num [P20, Q20_1, dot, Fin.sum_univ_succ]

def V21 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, 1], ![-2, 1, -8, 1, 1, 1, -128]}
def Y21 : Fin 7 → ℚ := ![(1726780627 / 38301766863), (-1726780627 / 63836278105), 0, (-101575331 / 12767255621), (-156980057 / 38301766863), (-132829279 / 63836278105), (-40157689 / 38301766863)]

theorem correction_20_1 : Correction P20 A20_1 W20_1 A20_1 Z20_1 1 := by
  apply Correction.accept projection_20_1
  intro i hi
  fin_cases i <;> (try norm_num [A20_1] at hi) <;> norm_num [Z20_1]

theorem correction_20_0 : Correction P20 A20_0 W20_0 A20_1 Z20_1 2 := by
  refine Correction.delete (z := Z20_0) (θ := (12155 / 45193)) (a := ⟨5, by decide⟩) projection_20_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A20_0]
  · norm_num [Z20_0]
  · norm_num [Z20_0, W20_0]
  · norm_num
  · norm_num
  · norm_num [mix, W20_0, Z20_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A20_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W20_0, Z20_0]
  · have htail := (correction_20_1).warm_congr (mix W20_0 Z20_0 (12155 / 45193)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A20_1] at hi) <;>
        norm_num [W20_1, mix, W20_0, Z20_0])
    simpa only [show A20_0 \ {⟨5, by decide⟩} = A20_1 by decide] using htail

theorem stage_20 (hc : IsCorralAt (realSet V20) (vector Y20)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V20) (vector Y20)
      (realSet V21) (vector Y21) 2 ∧
    IsCorralAt (realSet V21) (vector Y21) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V20) (vector Y20) C y n →
      C = realSet V21 ∧ y = vector Y21 ∧ n = 2 := by
  have hinj : Function.Injective P20 := by decide
  apply stage P20 V20 V21 Y20 Y21 (P20 (⟨7, by decide⟩ : Fin 8)) W20_0 Z20_1 A20_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y20, P20]
  · norm_num [dot, P20, Y20, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W20_0]
  · norm_num [W20_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P20, W20_0, Y20, Fin.sum_univ_succ]
  · exact point_20_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W20_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W20_0]
  · simpa only [show A20_0 = Finset.univ by decide] using correction_20_0

def P21 : Fin 8 → Fin 7 → ℚ := ![![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, 1], ![-2, 1, -8, 1, 1, 1, -128], ![-2, 1, -8, 1, 1, 1, 1]]
def A21_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W21_0 : Fin 8 → ℚ := ![(78330314353 / 114905300589), (82280506213 / 2872632514725), (3496249720 / 114905300589), (20311480895 / 114905300589), (756990056 / 12767255621), (4920700568 / 319181390525), (891672664 / 114905300589), 0]
def Z21_0 : Fin 8 → ℚ := ![(2 / 3), (4 / 495), (1 / 33), (19 / 99), (1 / 17), (1 / 65), (1 / 129), (33038 / 1567995)]
def Q21_0 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]
theorem point_21_0 : point P21 A21_0 Z21_0 = Q21_0 := by
  funext r
  fin_cases r <;> norm_num [point, P21, A21_0, Z21_0, Q21_0]
theorem projection_21_0 : Projection P21 A21_0 Z21_0 := by
  apply projection_of_point P21 A21_0 Z21_0 Q21_0
  · norm_num [A21_0, Z21_0]
  · exact point_21_0
  · intro i hi
    fin_cases i <;> (try norm_num [A21_0] at hi) <;>
      norm_num [P21, Q21_0, dot, Fin.sum_univ_succ]

def V22 : Finset (Fin 7 → ℚ) := {![1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1], ![-2, -4, 1, 1, 1, 1, 1], ![-2, 1, -8, -16, 1, 1, 1], ![-2, 1, -8, 1, 1, -64, 1], ![-2, 1, -8, 1, 1, 1, -128], ![-2, 1, -8, 1, 1, 1, 1]}
def Y22 : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 0]

theorem correction_21_0 : Correction P21 A21_0 W21_0 A21_0 Z21_0 1 := by
  apply Correction.accept projection_21_0
  intro i hi
  fin_cases i <;> (try norm_num [A21_0] at hi) <;> norm_num [Z21_0]

theorem stage_21 (hc : IsCorralAt (realSet V21) (vector Y21)) :
    WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V21) (vector Y21)
      (realSet V22) (vector Y22) 1 ∧
    IsCorralAt (realSet V22) (vector Y22) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 6) (realSet V21) (vector Y21) C y n →
      C = realSet V22 ∧ y = vector Y22 ∧ n = 1 := by
  have hinj : Function.Injective P21 := by decide
  apply stage P21 V21 V22 Y21 Y22 (P21 (⟨7, by decide⟩ : Fin 8)) W21_0 Z21_0 A21_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y21, P21]
  · norm_num [dot, P21, Y21, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W21_0]
  · norm_num [W21_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P21, W21_0, Y21, Fin.sum_univ_succ]
  · exact point_21_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W21_0]
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [W21_0]
  · simpa only [show A21_0 = Finset.univ by decide] using correction_21_0

def suffix_22 (_hc : IsCorralAt (realSet V22) (vector Y22)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V22) (vector Y22) 0 :=
  .terminal (by
    have hy : vector Y22 = 0 := by
      ext r
      fin_cases r <;> norm_num [vector, Y22]
    rw [hy]
    simp)
def suffix_21 (hc : IsCorralAt (realSet V21) (vector Y21)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V21) (vector Y21) 1 :=
  let h := stage_21 hc
  .step 1 h.1 h.2.2 (suffix_22 h.2.1)
def suffix_20 (hc : IsCorralAt (realSet V20) (vector Y20)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V20) (vector Y20) 2 :=
  let h := stage_20 hc
  .step 2 h.1 h.2.2 (suffix_21 h.2.1)
def suffix_19 (hc : IsCorralAt (realSet V19) (vector Y19)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V19) (vector Y19) 3 :=
  let h := stage_19 hc
  .step 2 h.1 h.2.2 (suffix_20 h.2.1)
def suffix_18 (hc : IsCorralAt (realSet V18) (vector Y18)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V18) (vector Y18) 4 :=
  let h := stage_18 hc
  .step 2 h.1 h.2.2 (suffix_19 h.2.1)
def suffix_17 (hc : IsCorralAt (realSet V17) (vector Y17)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V17) (vector Y17) 5 :=
  let h := stage_17 hc
  .step 2 h.1 h.2.2 (suffix_18 h.2.1)
def suffix_16 (hc : IsCorralAt (realSet V16) (vector Y16)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V16) (vector Y16) 6 :=
  let h := stage_16 hc
  .step 2 h.1 h.2.2 (suffix_17 h.2.1)
def suffix_15 (hc : IsCorralAt (realSet V15) (vector Y15)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V15) (vector Y15) 7 :=
  let h := stage_15 hc
  .step 2 h.1 h.2.2 (suffix_16 h.2.1)
def suffix_14 (hc : IsCorralAt (realSet V14) (vector Y14)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V14) (vector Y14) 8 :=
  let h := stage_14 hc
  .step 1 h.1 h.2.2 (suffix_15 h.2.1)
def suffix_13 (hc : IsCorralAt (realSet V13) (vector Y13)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V13) (vector Y13) 9 :=
  let h := stage_13 hc
  .step 2 h.1 h.2.2 (suffix_14 h.2.1)
def suffix_12 (hc : IsCorralAt (realSet V12) (vector Y12)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V12) (vector Y12) 10 :=
  let h := stage_12 hc
  .step 2 h.1 h.2.2 (suffix_13 h.2.1)
def suffix_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V11) (vector Y11) 11 :=
  let h := stage_11 hc
  .step 2 h.1 h.2.2 (suffix_12 h.2.1)
def suffix_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V10) (vector Y10) 12 :=
  let h := stage_10 hc
  .step 2 h.1 h.2.2 (suffix_11 h.2.1)
def suffix_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V9) (vector Y9) 13 :=
  let h := stage_9 hc
  .step 2 h.1 h.2.2 (suffix_10 h.2.1)
def suffix_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V8) (vector Y8) 14 :=
  let h := stage_8 hc
  .step 1 h.1 h.2.2 (suffix_9 h.2.1)
def suffix_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V7) (vector Y7) 15 :=
  let h := stage_7 hc
  .step 1 h.1 h.2.2 (suffix_8 h.2.1)
def suffix_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V6) (vector Y6) 16 :=
  let h := stage_6 hc
  .step 2 h.1 h.2.2 (suffix_7 h.2.1)
def suffix_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V5) (vector Y5) 17 :=
  let h := stage_5 hc
  .step 2 h.1 h.2.2 (suffix_6 h.2.1)
def suffix_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V4) (vector Y4) 18 :=
  let h := stage_4 hc
  .step 2 h.1 h.2.2 (suffix_5 h.2.1)
def suffix_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V3) (vector Y3) 19 :=
  let h := stage_3 hc
  .step 1 h.1 h.2.2 (suffix_4 h.2.1)
def suffix_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V2) (vector Y2) 20 :=
  let h := stage_2 hc
  .step 2 h.1 h.2.2 (suffix_3 h.2.1)
def suffix_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V1) (vector Y1) 21 :=
  let h := stage_1 hc
  .step 1 h.1 h.2.2 (suffix_2 h.2.1)
def suffix_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V0) (vector Y0) 22 :=
  let h := stage_0 hc
  .step 1 h.1 h.2.2 (suffix_1 h.2.1)
def certificate : ForcedWolfeSuffix (Counter.boxOracle 2 6) (realSet V0) (vector Y0) 22 :=
  suffix_0 (by
    have h := initial_corral Y0
    simpa only [show V0 = {Y0} by decide] using h)
theorem exact_run :
    Nonempty (WolfeRun (Counter.boxOracle 2 6) (Counter.vertex (Counter.widths 2 6) ∅) 22) ∧
    ∀ M, WolfeRun (Counter.boxOracle 2 6) (Counter.vertex (Counter.widths 2 6) ∅) M → M = 22 := by
  have hC : realSet V0 = {vector Y0} := by
    rw [show V0 = {Y0} by decide]
    simp [realSet]
  have hy : vector Y0 = Counter.vertex (Counter.widths 2 6) ∅ := by
    ext r
    fin_cases r <;> norm_num [vector, Y0, Counter.vertex]
  have h : Nonempty (WolfeRun (Counter.boxOracle 2 6) (vector Y0) 22) ∧
      ∀ M, WolfeRun (Counter.boxOracle 2 6) (vector Y0) M → M = 22 :=
    ⟨⟨certificate.to_run hC⟩, fun _ run => certificate.length hC run⟩
  simpa only [hy] using h

end
end SPLP.CounterTwo.K7

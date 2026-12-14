/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part0

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P4 : Fin 5 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, -256], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, -256]]
def A4_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W4_0 : Fin 5 → ℚ := ![(931 / 953), (1 / 129), (1 / 257), (361508 / 31594809), 0]
def Z4_0 : Fin 5 → ℚ := ![(1426 / 1493), (-272153 / 12518805), (-638489 / 24940565), (201805831 / 3217332885), (2862 / 97045)]
def Q4_0 : Fin 8 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0, 0]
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
def W4_1 : Fin 5 → ℚ := ![(1431377 / 1469526), (128 / 33153), 0, (1150565 / 63189618), (1 / 257)]
def Z4_1 : Fin 5 → ℚ := ![(373888739 / 383976107), (170409383 / 49532917803), 0, (917294365 / 49532917803), (1655556 / 383976107)]
def Q4_1 : Fin 8 → ℚ := ![(353714003 / 383976107), (333539267 / 383976107), (293189795 / 383976107), (212490851 / 383976107), (51092963 / 383976107), (-164091673 / 383976107), 0, (-41501785 / 383976107)]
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

def V5 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, -256]}
def Y5 : Fin 8 → ℚ := ![(353714003 / 383976107), (333539267 / 383976107), (293189795 / 383976107), (212490851 / 383976107), (51092963 / 383976107), (-164091673 / 383976107), 0, (-41501785 / 383976107)]

theorem correction_4_1 : Correction P4 A4_1 W4_1 A4_1 Z4_1 1 := by
  apply Correction.accept projection_4_1
  intro i hi
  fin_cases i <;> (try norm_num [A4_1] at hi) <;> norm_num [Z4_1]

theorem correction_4_0 : Correction P4 A4_0 W4_0 A4_1 Z4_1 2 := by
  refine Correction.delete (z := Z4_0) (θ := (97045 / 735534)) (a := ⟨2, by decide⟩) projection_4_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A4_0]
  · norm_num [Z4_0]
  · norm_num [Z4_0, W4_0]
  · norm_num
  · norm_num
  · norm_num [mix, W4_0, Z4_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A4_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W4_0, Z4_0]
  · have htail := (correction_4_1).warm_congr (mix W4_0 Z4_0 (97045 / 735534)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A4_1] at hi) <;>
        norm_num [W4_1, mix, W4_0, Z4_0])
    simpa only [show A4_0 \ {⟨2, by decide⟩} = A4_1 by decide] using htail

theorem stage_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V4) (vector Y4)
      (realSet V5) (vector Y5) 2 ∧
    IsCorralAt (realSet V5) (vector Y5) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V4) (vector Y4) C y n →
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
    have hne : i ≠ (⟨4, by decide⟩ : Fin 5) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W4_0]
  · simpa only [show A4_0 = Finset.univ by decide] using correction_4_0

def P5 : Fin 5 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, -256], ![-2, -4, -8, -16, -32, 1, -128, 1]]
def A5_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W5_0 : Fin 5 → ℚ := ![(373888739 / 383976107), (170409383 / 49532917803), (917294365 / 49532917803), (1655556 / 383976107), 0]
def Z5_0 : Fin 5 → ℚ := ![(1426 / 1493), (-272153 / 12518805), (7150 / 192597), (1 / 257), (638489 / 24940565)]
def Q5_0 : Fin 8 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0, 0]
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
def W5_1 : Fin 5 → ℚ := ![(716369 / 737622), 0, (15535 / 737622), (207258799 / 48719195478), (170409383 / 48719195478)]
def Z5_1 : Fin 5 → ℚ := ![(98436451 / 101461163), 0, (2101060 / 101461163), (1 / 257), (135917401 / 26075518891)]
def Q5_1 : Fin 8 → ℚ := ![(92387027 / 101461163), (86337603 / 101461163), (74238755 / 101461163), (50041059 / 101461163), (1645667 / 101461163), (-35107737 / 101461163), (-17689945 / 101461163), 0]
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

def V6 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, -256], ![-2, -4, -8, -16, -32, 1, -128, 1]}
def Y6 : Fin 8 → ℚ := ![(92387027 / 101461163), (86337603 / 101461163), (74238755 / 101461163), (50041059 / 101461163), (1645667 / 101461163), (-35107737 / 101461163), (-17689945 / 101461163), 0]

theorem correction_5_1 : Correction P5 A5_1 W5_1 A5_1 Z5_1 1 := by
  apply Correction.accept projection_5_1
  intro i hi
  fin_cases i <;> (try norm_num [A5_1] at hi) <;> norm_num [Z5_1]

theorem correction_5_0 : Correction P5 A5_0 W5_0 A5_1 Z5_1 2 := by
  refine Correction.delete (z := Z5_0) (θ := (16537378573235 / 121037628021606)) (a := ⟨1, by decide⟩) projection_5_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A5_0]
  · norm_num [Z5_0]
  · norm_num [Z5_0, W5_0]
  · norm_num
  · norm_num
  · norm_num [mix, W5_0, Z5_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A5_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W5_0, Z5_0]
  · have htail := (correction_5_1).warm_congr (mix W5_0 Z5_0 (16537378573235 / 121037628021606)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A5_1] at hi) <;>
        norm_num [W5_1, mix, W5_0, Z5_0])
    simpa only [show A5_0 \ {⟨1, by decide⟩} = A5_1 by decide] using htail

theorem stage_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V5) (vector Y5)
      (realSet V6) (vector Y6) 2 ∧
    IsCorralAt (realSet V6) (vector Y6) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V5) (vector Y5) C y n →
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
    have hne : i ≠ (⟨4, by decide⟩ : Fin 5) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W5_0]
  · simpa only [show A5_0 = Finset.univ by decide] using correction_5_0

def P6 : Fin 5 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, -256], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256]]
def A6_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W6_0 : Fin 5 → ℚ := ![(98436451 / 101461163), (2101060 / 101461163), (1 / 257), (135917401 / 26075518891), 0]
def Z6_0 : Fin 5 → ℚ := ![(1426 / 1493), (1 / 65), (-57424516 / 3217332885), (638489 / 24940565), (272153 / 12518805)]
def Q6_0 : Fin 8 → ℚ := ![(1292 / 1493), (1158 / 1493), (890 / 1493), (354 / 1493), (-718 / 1493), 0, 0, 0]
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
def W6_1 : Fin 5 → ℚ := ![(25227859682 / 26075518891), (515127407 / 26075518891), 0, (231070639 / 26075518891), (1 / 257)]
def Z6_1 : Fin 5 → ℚ := ![(1645954866781 / 1701594633728), (33500667361 / 1701594633728), 0, (15049719137 / 1701594633728), (7089380449 / 1701594633728)]
def Q6_1 : Fin 8 → ℚ := ![(1534675332887 / 1701594633728), (1423395798993 / 1701594633728), (1200836731205 / 1701594633728), (44454035037 / 100093801984), (-12228879593 / 154690421248), (-475948744737 / 1701594633728), (-239819134945 / 1701594633728), (-120376141665 / 1701594633728)]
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

def V7 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256]}
def Y7 : Fin 8 → ℚ := ![(1534675332887 / 1701594633728), (1423395798993 / 1701594633728), (1200836731205 / 1701594633728), (44454035037 / 100093801984), (-12228879593 / 154690421248), (-475948744737 / 1701594633728), (-239819134945 / 1701594633728), (-120376141665 / 1701594633728)]

theorem correction_6_1 : Correction P6 A6_1 W6_1 A6_1 Z6_1 1 := by
  apply Correction.accept projection_6_1
  intro i hi
  fin_cases i <;> (try norm_num [A6_1] at hi) <;> norm_num [Z6_1]

theorem correction_6_0 : Correction P6 A6_0 W6_0 A6_1 Z6_1 2 := by
  refine Correction.delete (z := Z6_0) (θ := (12518805 / 69943321)) (a := ⟨2, by decide⟩) projection_6_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A6_0]
  · norm_num [Z6_0]
  · norm_num [Z6_0, W6_0]
  · norm_num
  · norm_num
  · norm_num [mix, W6_0, Z6_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A6_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W6_0, Z6_0]
  · have htail := (correction_6_1).warm_congr (mix W6_0 Z6_0 (12518805 / 69943321)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A6_1] at hi) <;>
        norm_num [W6_1, mix, W6_0, Z6_0])
    simpa only [show A6_0 \ {⟨2, by decide⟩} = A6_1 by decide] using htail

theorem stage_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V6) (vector Y6)
      (realSet V7) (vector Y7) 2 ∧
    IsCorralAt (realSet V7) (vector Y7) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V6) (vector Y6) C y n →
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
    have hne : i ≠ (⟨4, by decide⟩ : Fin 5) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W6_0]
  · simpa only [show A6_0 = Finset.univ by decide] using correction_6_0

def P7 : Fin 5 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256], ![-2, -4, -8, -16, 1, 1, 1, 1]]
def A7_0 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
def W7_0 : Fin 5 → ℚ := ![(1645954866781 / 1701594633728), (33500667361 / 1701594633728), (15049719137 / 1701594633728), (7089380449 / 1701594633728), 0]
def Z7_0 : Fin 5 → ℚ := ![(185 / 202), (5535061865 / 345621662482), (2734536553 / 345621662482), (1358763881 / 345621662482), (982659769449 / 17453893955341)]
def Q7_0 : Fin 8 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), (27885706615 / 345621662482), (-14157358743 / 345621662482), (-7133552855 / 345621662482), (-3580654935 / 345621662482)]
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

def V8 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256], ![-2, -4, -8, -16, 1, 1, 1, 1]}
def Y8 : Fin 8 → ℚ := ![(151 / 202), (117 / 202), (49 / 202), (-87 / 202), (27885706615 / 345621662482), (-14157358743 / 345621662482), (-7133552855 / 345621662482), (-3580654935 / 345621662482)]

theorem correction_7_0 : Correction P7 A7_0 W7_0 A7_0 Z7_0 1 := by
  apply Correction.accept projection_7_0
  intro i hi
  fin_cases i <;> (try norm_num [A7_0] at hi) <;> norm_num [Z7_0]

theorem stage_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V7) (vector Y7)
      (realSet V8) (vector Y8) 1 ∧
    IsCorralAt (realSet V8) (vector Y8) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V7) (vector Y7) C y n →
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
    have hne : i ≠ (⟨4, by decide⟩ : Fin 5) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W7_0]
  · simpa only [show A7_0 = Finset.univ by decide] using correction_7_0


end
end SPLP.CounterTwo.K8

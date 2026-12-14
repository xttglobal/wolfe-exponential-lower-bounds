/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part2

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P12 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, -8, 1, 1, -64, 1, -256], ![-2, -4, 1, 1, 1, -64, 1, 1]]
def A12_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W12_0 : Fin 7 → ℚ := ![(112433802937480649 / 127097625566626945), (291917923202994 / 127097625566626945), (8825658778919816 / 127097625566626945), (3995080860983896 / 127097625566626945), (208451820956151 / 25419525113325389), (101781192251767 / 25419525113325389), 0]
def Z12_0 : Fin 7 → ℚ := ![(3341823684973392554 / 4159655550601993951), (-608641461159513281 / 12478966651805981853), (75641549447480260 / 734056861870940109), (971720447926516852 / 12478966651805981853), (5574328933294841 / 734056861870940109), (942339203209939 / 244685620623646703), (661687378281917014 / 12478966651805981853)]
def Q12_0 : Fin 8 → ℚ := ![(1706159953716189760 / 4159655550601993951), (70496222458986966 / 4159655550601993951), (-71515829718215740 / 244685620623646703), (18930660807762990 / 244685620623646703), (9752158597938510 / 244685620623646703), (-4951095903568782 / 244685620623646703), (4989476491968540 / 244685620623646703), (2504445398692380 / 244685620623646703)]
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
def W12_1 : Fin 7 → ℚ := ![(215686413660652271 / 244827757705786561), 0, (17370864707145968 / 244827757705786561), (8207000939997952 / 244827757705786561), (2001021379891839 / 244827757705786561), (978621171692543 / 244827757705786561), (583835846405988 / 244827757705786561)]
def Z12_1 : Fin 7 → ℚ := ![(1285442913094106 / 1461955741927339), 0, (17521805472061520 / 247070520385720291), (8280009281540224 / 247070520385720291), (5728029316029646 / 741211561157160873), (959869267140890 / 247070520385720291), (3478922840191583 / 741211561157160873)]
def Q12_1 : Fin 8 → ℚ := ![(932417255427640 / 1461955741927339), (579391597761174 / 1461955741927339), (-10968723749052353 / 247070520385720291), (-50800172639325549 / 247070520385720291), (-26169785905107101 / 247070520385720291), (-87603227001366 / 1461955741927339), (765259796445513 / 247070520385720291), (384118730511561 / 247070520385720291)]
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

def V13 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, -8, 1, 1, -64, 1, -256], ![-2, -4, 1, 1, 1, -64, 1, 1]}
def Y13 : Fin 8 → ℚ := ![(932417255427640 / 1461955741927339), (579391597761174 / 1461955741927339), (-10968723749052353 / 247070520385720291), (-50800172639325549 / 247070520385720291), (-26169785905107101 / 247070520385720291), (-87603227001366 / 1461955741927339), (765259796445513 / 247070520385720291), (384118730511561 / 247070520385720291)]

theorem correction_12_1 : Correction P12 A12_1 W12_1 A12_1 Z12_1 1 := by
  apply Correction.accept projection_12_1
  intro i hi
  fin_cases i <;> (try norm_num [A12_1] at hi) <;> norm_num [Z12_1]

theorem correction_12_0 : Correction P12 A12_0 W12_0 A12_1 Z12_1 2 := by
  refine Correction.delete (z := Z12_0) (θ := (3642834028714621778020154799267882 / 80999718563491157686228947899224427)) (a := ⟨1, by decide⟩) projection_12_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A12_0]
  · norm_num [Z12_0]
  · norm_num [Z12_0, W12_0]
  · norm_num
  · norm_num
  · norm_num [mix, W12_0, Z12_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A12_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W12_0, Z12_0]
  · have htail := (correction_12_1).warm_congr (mix W12_0 Z12_0 (3642834028714621778020154799267882 / 80999718563491157686228947899224427)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A12_1] at hi) <;>
        norm_num [W12_1, mix, W12_0, Z12_0])
    simpa only [show A12_0 \ {⟨1, by decide⟩} = A12_1 by decide] using htail

theorem stage_12 (hc : IsCorralAt (realSet V12) (vector Y12)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V12) (vector Y12)
      (realSet V13) (vector Y13) 2 ∧
    IsCorralAt (realSet V13) (vector Y13) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V12) (vector Y12) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W12_0]
  · simpa only [show A12_0 = Finset.univ by decide] using correction_12_0

def P13 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, -8, 1, 1, -64, 1, -256], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256]]
def A13_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W13_0 : Fin 7 → ℚ := ![(1285442913094106 / 1461955741927339), (17521805472061520 / 247070520385720291), (8280009281540224 / 247070520385720291), (5728029316029646 / 741211561157160873), (959869267140890 / 247070520385720291), (3478922840191583 / 741211561157160873), 0]
def Z13_0 : Fin 7 → ℚ := ![(3635301429165270358 / 4234189149695216027), (319197963993543376 / 4234189149695216027), (25926954786786176 / 747209849946214593), (-31201889639293050 / 4234189149695216027), (-143559898975702766 / 12702567449085648081), (442183526778599159 / 12702567449085648081), (193293079348824644 / 12702567449085648081)]
def Q13_0 : Fin 8 → ℚ := ![(2437525988105379020 / 4234189149695216027), (1239750547045487682 / 4234189149695216027), (44154675488704495 / 249069949982071531), (-70128014011471845 / 249069949982071531), (-36126552672576405 / 249069949982071531), (-12227448596872014 / 249069949982071531), (-3080558755025895 / 249069949982071531), (-1546272682483815 / 249069949982071531)]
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
def W13_1 : Fin 7 → ℚ := ![(215502664388266736 / 246580080441455809), (17768838813710960 / 246580080441455809), (8338361528214656 / 246580080441455809), (2859738679356544 / 739740241324367427), 0, (9171300653011157 / 739740241324367427), (959869267140890 / 246580080441455809)]
def Z13_1 : Fin 7 → ℚ := ![(1278507181375256 / 1462979054091739), (17818053897000476 / 247243460141503891), (8361168905874380 / 247243460141503891), (2828431145045188 / 741730380424511673), 0, (9234620128115195 / 741730380424511673), (975506595157310 / 247243460141503891)]
def Q13_1 : Fin 8 → ℚ := ![(909563435942290 / 1462979054091739), (540619690509324 / 1462979054091739), (3145161480494623 / 247243460141503891), (-55663456107504201 / 247243460141503891), (-28675113752350649 / 247243460141503891), (-1086357752074698 / 19018727703192607), (-219429870732183 / 247243460141503891), (-3461734813924779 / 247243460141503891)]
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

def V14 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256]}
def Y14 : Fin 8 → ℚ := ![(909563435942290 / 1462979054091739), (540619690509324 / 1462979054091739), (3145161480494623 / 247243460141503891), (-55663456107504201 / 247243460141503891), (-28675113752350649 / 247243460141503891), (-1086357752074698 / 19018727703192607), (-219429870732183 / 247243460141503891), (-3461734813924779 / 247243460141503891)]

theorem correction_13_1 : Correction P13 A13_1 W13_1 A13_1 Z13_1 1 := by
  apply Correction.accept projection_13_1
  intro i hi
  fin_cases i <;> (try norm_num [A13_1] at hi) <;> norm_num [Z13_1]

theorem correction_13_0 : Correction P13 A13_0 W13_0 A13_1 Z13_1 2 := by
  refine Correction.delete (z := Z13_0) (θ := (6096402054080782785815551792566045 / 23831111527304940670764048208078498)) (a := ⟨4, by decide⟩) projection_13_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A13_0]
  · norm_num [Z13_0]
  · norm_num [Z13_0, W13_0]
  · norm_num
  · norm_num
  · norm_num [mix, W13_0, Z13_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A13_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W13_0, Z13_0]
  · have htail := (correction_13_1).warm_congr (mix W13_0 Z13_0 (6096402054080782785815551792566045 / 23831111527304940670764048208078498)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A13_1] at hi) <;>
        norm_num [W13_1, mix, W13_0, Z13_0])
    simpa only [show A13_0 \ {⟨4, by decide⟩} = A13_1 by decide] using htail

theorem stage_13 (hc : IsCorralAt (realSet V13) (vector Y13)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V13) (vector Y13)
      (realSet V14) (vector Y14) 2 ∧
    IsCorralAt (realSet V14) (vector Y14) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V13) (vector Y13) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W13_0]
  · simpa only [show A13_0 = Finset.univ by decide] using correction_13_0

def P14 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256], ![-2, -4, -8, 1, 1, 1, 1, 1]]
def A14_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W14_0 : Fin 7 → ℚ := ![(1278507181375256 / 1462979054091739), (17818053897000476 / 247243460141503891), (8361168905874380 / 247243460141503891), (2828431145045188 / 741730380424511673), (9234620128115195 / 741730380424511673), (975506595157310 / 247243460141503891), 0]
def Z14_0 : Fin 7 → ℚ := ![(50309746629116 / 59845070379079), (1 / 17), (1 / 33), (651261159982 / 179535211137237), (2220565441325 / 179535211137237), (237540344267 / 59845070379079), (1686771397197097 / 33573084482663319)]
def Q14_0 : Fin 8 → ℚ := ![(31239099129190 / 59845070379079), (12168451629264 / 59845070379079), (-17173283948210 / 59845070379079), 0, 0, (-2377839315906 / 59845070379079), (1198136089410 / 59845070379079), (-1202798097540 / 59845070379079)]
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

def V15 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256], ![-2, -4, -8, 1, 1, 1, 1, 1]}
def Y15 : Fin 8 → ℚ := ![(31239099129190 / 59845070379079), (12168451629264 / 59845070379079), (-17173283948210 / 59845070379079), 0, 0, (-2377839315906 / 59845070379079), (1198136089410 / 59845070379079), (-1202798097540 / 59845070379079)]

theorem correction_14_0 : Correction P14 A14_0 W14_0 A14_0 Z14_0 1 := by
  apply Correction.accept projection_14_0
  intro i hi
  fin_cases i <;> (try norm_num [A14_0] at hi) <;> norm_num [Z14_0]

theorem stage_14 (hc : IsCorralAt (realSet V14) (vector Y14)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V14) (vector Y14)
      (realSet V15) (vector Y15) 1 ∧
    IsCorralAt (realSet V15) (vector Y15) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V14) (vector Y14) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W14_0]
  · simpa only [show A14_0 = Finset.univ by decide] using correction_14_0

def P15 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1]]
def A15_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W15_0 : Fin 8 → ℚ := ![(50309746629116 / 59845070379079), (1 / 17), (1 / 33), (651261159982 / 179535211137237), (2220565441325 / 179535211137237), (237540344267 / 59845070379079), (1686771397197097 / 33573084482663319), 0]
def Z15_0 : Fin 8 → ℚ := ![(13 / 17), (975803 / 219804390), (-58224407 / 2417848290), (-43211 / 855270), (56369 / 855270), (1 / 257), (438297881 / 2417848290), (11953867 / 219804390)]
def Q15_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W15_1 : Fin 8 → ℚ := ![(753843584 / 902182171), (167693250917443 / 3038999740831329), (4765850677507 / 178764690637137), 0, (14394269 / 902182171), (236208708767 / 59588230212379), (179360504936809 / 3038999740831329), (651261159982 / 178764690637137)]
def Z15_1 : Fin 8 → ℚ := ![(107974412 / 129252553), (92868327857 / 1694113212171), (28827359323 / 1096190901993), 0, (2062007 / 129252553), (1 / 257), (1111757859001 / 18635245333881), (399140618 / 99653718363)]
def Q15_1 : Fin 8 → ℚ := ![(65418130 / 129252553), (22861848 / 129252553), (-34507070 / 129252553), 0, 0, (-4777902 / 129252553), (-2407470 / 129252553), 0]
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

def V16 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1]}
def Y16 : Fin 8 → ℚ := ![(65418130 / 129252553), (22861848 / 129252553), (-34507070 / 129252553), 0, 0, (-4777902 / 129252553), (-2407470 / 129252553), 0]

theorem correction_15_1 : Correction P15 A15_1 W15_1 A15_1 Z15_1 1 := by
  apply Correction.accept projection_15_1
  intro i hi
  fin_cases i <;> (try norm_num [A15_1] at hi) <;> norm_num [Z15_1]

theorem correction_15_0 : Correction P15 A15_0 W15_0 A15_1 Z15_1 2 := by
  refine Correction.delete (z := Z15_0) (θ := (185668044099268380 / 2771633380249651049)) (a := ⟨3, by decide⟩) projection_15_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A15_0]
  · norm_num [Z15_0]
  · norm_num [Z15_0, W15_0]
  · norm_num
  · norm_num
  · norm_num [mix, W15_0, Z15_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A15_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W15_0, Z15_0]
  · have htail := (correction_15_1).warm_congr (mix W15_0 Z15_0 (185668044099268380 / 2771633380249651049)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A15_1] at hi) <;>
        norm_num [W15_1, mix, W15_0, Z15_0])
    simpa only [show A15_0 \ {⟨3, by decide⟩} = A15_1 by decide] using htail

theorem stage_15 (hc : IsCorralAt (realSet V15) (vector Y15)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V15) (vector Y15)
      (realSet V16) (vector Y16) 2 ∧
    IsCorralAt (realSet V16) (vector Y16) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V15) (vector Y15) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W15_0]
  · simpa only [show A15_0 = Finset.univ by decide] using correction_15_0


end
end SPLP.CounterTwo.K8

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part4

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P20 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, -256], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, -256]]
def A20_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W20_0 : Fin 8 → ℚ := ![(90962169389 / 111867392041), (36433504439 / 1901745664697), (1764625337 / 111867392041), (213522762314 / 1901745664697), (10677095051 / 335602176123), (1 / 257), (341533062896 / 86249759263611), 0]
def Z20_0 : Fin 8 → ℚ := ![(13 / 17), (-497 / 9945), (1 / 65), (178 / 1105), (1 / 33), (-80819447 / 1208924145), (2097464 / 28114515), (332776 / 4703985)]
def Q20_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W20_1 : Fin 8 → ℚ := ![(23300711875948 / 28749919754537), (7504962522626 / 488748635827129), (452892561943 / 28749919754537), (56187440628445 / 488748635827129), (2736841989157 / 86249759263611), 0, (676665934469 / 86249759263611), (1 / 257)]
def Z20_1 : Fin 8 → ℚ := ![(5990273659201286 / 7391332609254859), (1926563733319312 / 125652654357332603), (116433438147641 / 7391332609254859), (14447301093145985 / 125652654357332603), (703605048698699 / 22173997827764577), 0, (173963685445483 / 22173997827764577), (28934081320697 / 7391332609254859)]
def Q20_1 : Fin 8 → ℚ := ![(3188155759094140 / 7391332609254859), (386037858986994 / 7391332609254859), (-1277184063579710 / 7391332609254859), 0, (-348322926430830 / 7391332609254859), (-176840870341806 / 7391332609254859), (-89105864900910 / 7391332609254859), (-44726290164270 / 7391332609254859)]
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

def V21 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, -256]}
def Y21 : Fin 8 → ℚ := ![(3188155759094140 / 7391332609254859), (386037858986994 / 7391332609254859), (-1277184063579710 / 7391332609254859), 0, (-348322926430830 / 7391332609254859), (-176840870341806 / 7391332609254859), (-89105864900910 / 7391332609254859), (-44726290164270 / 7391332609254859)]

theorem correction_20_1 : Correction P20 A20_1 W20_1 A20_1 Z20_1 1 := by
  apply Correction.accept projection_20_1
  intro i hi
  fin_cases i <;> (try norm_num [A20_1] at hi) <;> norm_num [Z20_1]

theorem correction_20_0 : Correction P20 A20_0 W20_0 A20_1 Z20_1 2 := by
  refine Correction.delete (z := Z20_0) (θ := (4703985 / 85523432)) (a := ⟨5, by decide⟩) projection_20_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A20_0]
  · norm_num [Z20_0]
  · norm_num [Z20_0, W20_0]
  · norm_num
  · norm_num
  · norm_num [mix, W20_0, Z20_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A20_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W20_0, Z20_0]
  · have htail := (correction_20_1).warm_congr (mix W20_0 Z20_0 (4703985 / 85523432)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A20_1] at hi) <;>
        norm_num [W20_1, mix, W20_0, Z20_0])
    simpa only [show A20_0 \ {⟨5, by decide⟩} = A20_1 by decide] using htail

theorem stage_20 (hc : IsCorralAt (realSet V20) (vector Y20)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V20) (vector Y20)
      (realSet V21) (vector Y21) 2 ∧
    IsCorralAt (realSet V21) (vector Y21) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V20) (vector Y20) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W20_0]
  · simpa only [show A20_0 = Finset.univ by decide] using correction_20_0

def P21 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, -256], ![-2, -4, 1, -16, 1, 1, 1, 1]]
def A21_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W21_0 : Fin 8 → ℚ := ![(5990273659201286 / 7391332609254859), (1926563733319312 / 125652654357332603), (116433438147641 / 7391332609254859), (14447301093145985 / 125652654357332603), (703605048698699 / 22173997827764577), (173963685445483 / 22173997827764577), (28934081320697 / 7391332609254859), 0]
def Z21_0 : Fin 8 → ℚ := ![(13 / 17), (-497 / 9945), (1 / 65), (178 / 1105), (1 / 33), (1 / 129), (1 / 257), (80819447 / 1208924145)]
def Q21_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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

def A21_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W21_1 : Fin 8 → ℚ := ![(6642922 / 8306693), 0, (7655 / 488629), (61471 / 488629), (5568749 / 177372327), (21204877 / 2710425063), (126159143 / 32273456821), (1926563733319312 / 122748639758793653)]
def Z21_1 : Fin 8 → ℚ := ![(17403932 / 21835633), 0, (20095 / 1284449), (160151 / 1284449), (1 / 33), (1 / 129), (1 / 257), (54897084492 / 2654361383113)]
def Q21_1 : Fin 8 → ℚ := ![(8540530 / 21835633), (-322872 / 21835633), (-156910 / 1284449), (-83070 / 1284449), 0, (-21726 / 1284449), 0, 0]
theorem point_21_1 : point P21 A21_1 Z21_1 = Q21_1 := by
  funext r
  fin_cases r <;> norm_num [point, P21, A21_1, Z21_1, Q21_1]
theorem projection_21_1 : Projection P21 A21_1 Z21_1 := by
  apply projection_of_point P21 A21_1 Z21_1 Q21_1
  · norm_num [A21_1, Z21_1]
  · exact point_21_1
  · intro i hi
    fin_cases i <;> (try norm_num [A21_1] at hi) <;>
      norm_num [P21, Q21_1, dot, Fin.sum_univ_succ]

def V22 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, -256], ![-2, -4, 1, -16, 1, 1, 1, 1]}
def Y22 : Fin 8 → ℚ := ![(8540530 / 21835633), (-322872 / 21835633), (-156910 / 1284449), (-83070 / 1284449), 0, (-21726 / 1284449), 0, 0]

theorem correction_21_1 : Correction P21 A21_1 W21_1 A21_1 Z21_1 1 := by
  apply Correction.accept projection_21_1
  intro i hi
  fin_cases i <;> (try norm_num [A21_1] at hi) <;> norm_num [Z21_1]

theorem correction_21_0 : Correction P21 A21_0 W21_0 A21_1 Z21_1 2 := by
  refine Correction.delete (z := Z21_0) (θ := (1127039783991797520 / 4800532090791462443)) (a := ⟨1, by decide⟩) projection_21_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A21_0]
  · norm_num [Z21_0]
  · norm_num [Z21_0, W21_0]
  · norm_num
  · norm_num
  · norm_num [mix, W21_0, Z21_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A21_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W21_0, Z21_0]
  · have htail := (correction_21_1).warm_congr (mix W21_0 Z21_0 (1127039783991797520 / 4800532090791462443)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A21_1] at hi) <;>
        norm_num [W21_1, mix, W21_0, Z21_0])
    simpa only [show A21_0 \ {⟨1, by decide⟩} = A21_1 by decide] using htail

theorem stage_21 (hc : IsCorralAt (realSet V21) (vector Y21)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V21) (vector Y21)
      (realSet V22) (vector Y22) 2 ∧
    IsCorralAt (realSet V22) (vector Y22) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V21) (vector Y21) C y n →
      C = realSet V22 ∧ y = vector Y22 ∧ n = 2 := by
  have hinj : Function.Injective P21 := by decide
  apply stage P21 V21 V22 Y21 Y22 (P21 (⟨7, by decide⟩ : Fin 8)) W21_0 Z21_1 A21_1 2 hc hinj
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
  · exact point_21_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W21_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W21_0]
  · simpa only [show A21_0 = Finset.univ by decide] using correction_21_0

def P22 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, -256], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, -256]]
def A22_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W22_0 : Fin 8 → ℚ := ![(17403932 / 21835633), (20095 / 1284449), (160151 / 1284449), (1 / 33), (1 / 129), (1 / 257), (54897084492 / 2654361383113), 0]
def Z22_0 : Fin 8 → ℚ := ![(2 / 3), (214043 / 13856950), (63379 / 554278), (-51905131 / 457279350), (-81071001 / 595848850), (-1494870497 / 10683708450), (378346584878 / 842232349475), (5978371 / 41570850)]
def Q22_0 : Fin 8 → ℚ := ![0, (145197 / 2771390), (-16133 / 554278), (-8541 / 554278), 0, (-11169 / 2771390), 0, 0]
theorem point_22_0 : point P22 A22_0 Z22_0 = Q22_0 := by
  funext r
  fin_cases r <;> norm_num [point, P22, A22_0, Z22_0, Q22_0]
theorem projection_22_0 : Projection P22 A22_0 Z22_0 := by
  apply projection_of_point P22 A22_0 Z22_0 Q22_0
  · norm_num [A22_0, Z22_0]
  · exact point_22_0
  · intro i hi
    fin_cases i <;> (try norm_num [A22_0] at hi) <;>
      norm_num [P22, Q22_0, dot, Fin.sum_univ_succ]

def A22_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W22_1 : Fin 8 → ℚ := ![(31171104168 / 39282303767), (36138512 / 2310723751), (287465224 / 2310723751), (224 / 8481), (128 / 33153), 0, (599716082208 / 18580529681791), (1 / 257)]
def Z22_1 : Fin 8 → ℚ := ![(8011805188176 / 10096799193619), (157908422798 / 10096799193619), (1256078166406 / 10096799193619), (8794564582018 / 333194373389427), (5006245711906 / 1302487095976851), 0, (154309485162186 / 4775786018581787), (39461654897 / 10096799193619)]
def Q22_1 : Fin 8 → ℚ := ![(3841817177290 / 10096799193619), (-130862559111 / 10096799193619), (-1207904304035 / 10096799193619), (-639478749195 / 10096799193619), 0, (-167248288251 / 10096799193619), 0, (-44846114910 / 10096799193619)]
theorem point_22_1 : point P22 A22_1 Z22_1 = Q22_1 := by
  funext r
  fin_cases r <;> norm_num [point, P22, A22_1, Z22_1, Q22_1]
theorem projection_22_1 : Projection P22 A22_1 Z22_1 := by
  apply projection_of_point P22 A22_1 Z22_1 Q22_1
  · norm_num [A22_1, Z22_1]
  · exact point_22_1
  · intro i hi
    fin_cases i <;> (try norm_num [A22_1] at hi) <;>
      norm_num [P22, Q22_1, dot, Fin.sum_univ_succ]

def V23 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, -256]}
def Y23 : Fin 8 → ℚ := ![(3841817177290 / 10096799193619), (-130862559111 / 10096799193619), (-1207904304035 / 10096799193619), (-639478749195 / 10096799193619), 0, (-167248288251 / 10096799193619), 0, (-44846114910 / 10096799193619)]

theorem correction_22_1 : Correction P22 A22_1 W22_1 A22_1 Z22_1 1 := by
  apply Correction.accept projection_22_1
  intro i hi
  fin_cases i <;> (try norm_num [A22_1] at hi) <;> norm_num [Z22_1]

theorem correction_22_0 : Correction P22 A22_0 W22_0 A22_1 Z22_1 2 := by
  refine Correction.delete (z := Z22_0) (θ := (41570850 / 1536441347)) (a := ⟨5, by decide⟩) projection_22_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A22_0]
  · norm_num [Z22_0]
  · norm_num [Z22_0, W22_0]
  · norm_num
  · norm_num
  · norm_num [mix, W22_0, Z22_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A22_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W22_0, Z22_0]
  · have htail := (correction_22_1).warm_congr (mix W22_0 Z22_0 (41570850 / 1536441347)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A22_1] at hi) <;>
        norm_num [W22_1, mix, W22_0, Z22_0])
    simpa only [show A22_0 \ {⟨5, by decide⟩} = A22_1 by decide] using htail

theorem stage_22 (hc : IsCorralAt (realSet V22) (vector Y22)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V22) (vector Y22)
      (realSet V23) (vector Y23) 2 ∧
    IsCorralAt (realSet V23) (vector Y23) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V22) (vector Y22) C y n →
      C = realSet V23 ∧ y = vector Y23 ∧ n = 2 := by
  have hinj : Function.Injective P22 := by decide
  apply stage P22 V22 V23 Y22 Y23 (P22 (⟨7, by decide⟩ : Fin 8)) W22_0 Z22_1 A22_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y22, P22]
  · norm_num [dot, P22, Y22, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W22_0]
  · norm_num [W22_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P22, W22_0, Y22, Fin.sum_univ_succ]
  · exact point_22_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W22_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W22_0]
  · simpa only [show A22_0 = Finset.univ by decide] using correction_22_0

def P23 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, -256], ![-2, 1, 1, 1, -32, 1, -128, 1]]
def A23_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W23_0 : Fin 8 → ℚ := ![(8011805188176 / 10096799193619), (157908422798 / 10096799193619), (1256078166406 / 10096799193619), (8794564582018 / 333194373389427), (5006245711906 / 1302487095976851), (154309485162186 / 4775786018581787), (39461654897 / 10096799193619), 0]
def Z23_0 : Fin 8 → ℚ := ![(2 / 3), (214043 / 13856950), (63379 / 554278), (-51905131 / 457279350), (-81071001 / 595848850), (6081734491 / 19663012050), (1 / 257), (1494870497 / 10683708450)]
def Q23_0 : Fin 8 → ℚ := ![0, (145197 / 2771390), (-16133 / 554278), (-8541 / 554278), 0, (-11169 / 2771390), 0, 0]
theorem point_23_0 : point P23 A23_0 Z23_0 = Q23_0 := by
  funext r
  fin_cases r <;> norm_num [point, P23, A23_0, Z23_0, Q23_0]
theorem projection_23_0 : Projection P23 A23_0 Z23_0 := by
  apply projection_of_point P23 A23_0 Z23_0 Q23_0
  · norm_num [A23_0, Z23_0]
  · exact point_23_0
  · intro i hi
    fin_cases i <;> (try norm_num [A23_0] at hi) <;>
      norm_num [P23, Q23_0, dot, Fin.sum_univ_succ]

def A23_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W23_1 : Fin 8 → ℚ := ![(15577181096 / 19717576599), (6044464 / 386619149), (47989976 / 386619149), (32 / 1419), 0, (8658504160 / 216893342589), (1696435452071 / 434108738929117), (5006245711906 / 1302326216787351)]
def Z23_1 : Fin 8 → ℚ := ![(670095926128 / 848271502257), (4420643614 / 282757167419), (35096517206 / 282757167419), (209801765746 / 9330986524827), 0, (373107862940 / 9330986524827), (1 / 257), (856231973194 / 218005776080049)]
def Q23_1 : Fin 8 → ℚ := ![(104581591290 / 282757167419), (-3148277391 / 282757167419), (-33111487435 / 282757167419), (-17529610995 / 282757167419), 0, (-4584667491 / 282757167419), (-2432130030 / 282757167419), 0]
theorem point_23_1 : point P23 A23_1 Z23_1 = Q23_1 := by
  funext r
  fin_cases r <;> norm_num [point, P23, A23_1, Z23_1, Q23_1]
theorem projection_23_1 : Projection P23 A23_1 Z23_1 := by
  apply projection_of_point P23 A23_1 Z23_1 Q23_1
  · norm_num [A23_1, Z23_1]
  · exact point_23_1
  · intro i hi
    fin_cases i <;> (try norm_num [A23_1] at hi) <;>
      norm_num [P23, Q23_1, dot, Fin.sum_univ_succ]

def V24 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, -256], ![-2, 1, 1, 1, -32, 1, -128, 1]}
def Y24 : Fin 8 → ℚ := ![(104581591290 / 282757167419), (-3148277391 / 282757167419), (-33111487435 / 282757167419), (-17529610995 / 282757167419), 0, (-4584667491 / 282757167419), (-2432130030 / 282757167419), 0]

theorem correction_23_1 : Correction P23 A23_1 W23_1 A23_1 Z23_1 1 := by
  apply Correction.accept projection_23_1
  intro i hi
  fin_cases i <;> (try norm_num [A23_1] at hi) <;> norm_num [Z23_1]

theorem correction_23_0 : Correction P23 A23_0 W23_0 A23_1 Z23_1 2 := by
  refine Correction.delete (z := Z23_0) (θ := (69371296517595846700 / 2525044149085651274557)) (a := ⟨4, by decide⟩) projection_23_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A23_0]
  · norm_num [Z23_0]
  · norm_num [Z23_0, W23_0]
  · norm_num
  · norm_num
  · norm_num [mix, W23_0, Z23_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A23_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W23_0, Z23_0]
  · have htail := (correction_23_1).warm_congr (mix W23_0 Z23_0 (69371296517595846700 / 2525044149085651274557)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A23_1] at hi) <;>
        norm_num [W23_1, mix, W23_0, Z23_0])
    simpa only [show A23_0 \ {⟨4, by decide⟩} = A23_1 by decide] using htail

theorem stage_23 (hc : IsCorralAt (realSet V23) (vector Y23)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V23) (vector Y23)
      (realSet V24) (vector Y24) 2 ∧
    IsCorralAt (realSet V24) (vector Y24) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V23) (vector Y23) C y n →
      C = realSet V24 ∧ y = vector Y24 ∧ n = 2 := by
  have hinj : Function.Injective P23 := by decide
  apply stage P23 V23 V24 Y23 Y24 (P23 (⟨7, by decide⟩ : Fin 8)) W23_0 Z23_1 A23_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y23, P23]
  · norm_num [dot, P23, Y23, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W23_0]
  · norm_num [W23_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P23, W23_0, Y23, Fin.sum_univ_succ]
  · exact point_23_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W23_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W23_0]
  · simpa only [show A23_0 = Finset.univ by decide] using correction_23_0


end
end SPLP.CounterTwo.K8

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part3

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P16 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, -256], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, -256]]
def A16_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W16_0 : Fin 8 → ℚ := ![(107974412 / 129252553), (92868327857 / 1694113212171), (28827359323 / 1096190901993), (2062007 / 129252553), (1 / 257), (1111757859001 / 18635245333881), (399140618 / 99653718363), 0]
def Z16_0 : Fin 8 → ℚ := ![(13 / 17), (-16169939 / 109902195), (-212348449 / 1208924145), (1 / 65), (-10677592 / 109902195), (174847561 / 402974715), (268129 / 2555865), (43211 / 427635)]
def Q16_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W16_1 : Fin 8 → ℚ := ![(193613193163 / 232525342847), (557857907507 / 11858792485197), (142119499825 / 7673336313951), (3704458447 / 232525342847), 0, (9662146972981 / 130446717337167), (5504409389 / 697576028541), (1 / 257)]
def Z16_1 : Fin 8 → ℚ := ![(49775042767541 / 59780527428529), (143314648303789 / 3048806898854979), (36468981910895 / 1972757405141457), (952376810369 / 59780527428529), 0, (2486063406570587 / 33536875887404769), (1415133545923 / 179341582285587), (234699288257 / 59780527428529)]
def Q16_1 : Fin 8 → ℚ := ![(29764073445565 / 59780527428529), (9753104123589 / 59780527428529), (-15339748994960 / 59780527428529), 0, 0, (-2123965245456 / 59780527428529), (-1070215046160 / 59780527428529), (-537189653520 / 59780527428529)]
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

def V17 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, -256]}
def Y17 : Fin 8 → ℚ := ![(29764073445565 / 59780527428529), (9753104123589 / 59780527428529), (-15339748994960 / 59780527428529), 0, 0, (-2123965245456 / 59780527428529), (-1070215046160 / 59780527428529), (-537189653520 / 59780527428529)]

theorem correction_16_1 : Correction P16 A16_1 W16_1 A16_1 Z16_1 1 := by
  apply Correction.accept projection_16_1
  intro i hi
  fin_cases i <;> (try norm_num [A16_1] at hi) <;> norm_num [Z16_1]

theorem correction_16_0 : Correction P16 A16_0 W16_0 A16_1 Z16_1 2 := by
  refine Correction.delete (z := Z16_0) (θ := (427635 / 11105227)) (a := ⟨4, by decide⟩) projection_16_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A16_0]
  · norm_num [Z16_0]
  · norm_num [Z16_0, W16_0]
  · norm_num
  · norm_num
  · norm_num [mix, W16_0, Z16_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A16_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W16_0, Z16_0]
  · have htail := (correction_16_1).warm_congr (mix W16_0 Z16_0 (427635 / 11105227)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A16_1] at hi) <;>
        norm_num [W16_1, mix, W16_0, Z16_0])
    simpa only [show A16_0 \ {⟨4, by decide⟩} = A16_1 by decide] using htail

theorem stage_16 (hc : IsCorralAt (realSet V16) (vector Y16)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V16) (vector Y16)
      (realSet V17) (vector Y17) 2 ∧
    IsCorralAt (realSet V17) (vector Y17) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V16) (vector Y16) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W16_0]
  · simpa only [show A16_0 = Finset.univ by decide] using correction_16_0

def P17 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, -256], ![-2, -4, 1, -16, -32, 1, 1, 1]]
def A17_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W17_0 : Fin 8 → ℚ := ![(49775042767541 / 59780527428529), (143314648303789 / 3048806898854979), (36468981910895 / 1972757405141457), (952376810369 / 59780527428529), (2486063406570587 / 33536875887404769), (1415133545923 / 179341582285587), (234699288257 / 59780527428529), 0]
def Z17_0 : Fin 8 → ℚ := ![(13 / 17), (-497 / 9945), (-8587 / 109395), (1 / 65), (26209 / 109395), (1 / 129), (1 / 257), (10677592 / 109902195)]
def Q17_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W17_1 : Fin 8 → ℚ := ![(4405726 / 5374919), (16 / 561), 0, (85069 / 5374919), (9655189 / 91373623), (234470447 / 29814675693), (1391400973 / 355008025031), (36468981910895 / 1969229514846957)]
def Z17_1 : Fin 8 → ℚ := ![(49451636 / 60416959), (82703594 / 3081264909), 0, (955649 / 60416959), (109747499 / 1027088303), (1 / 129), (1 / 257), (40740584675 / 2003003441727)]
def Q17_1 : Fin 8 → ℚ := ![(27520990 / 60416959), (5590344 / 60416959), (-12279410 / 60416959), 0, (-3348930 / 60416959), (-1700226 / 60416959), 0, 0]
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

def V18 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, -256], ![-2, -4, 1, -16, -32, 1, 1, 1]}
def Y18 : Fin 8 → ℚ := ![(27520990 / 60416959), (5590344 / 60416959), (-12279410 / 60416959), 0, (-3348930 / 60416959), (-1700226 / 60416959), 0, 0]

theorem correction_17_1 : Correction P17 A17_1 W17_1 A17_1 Z17_1 1 := by
  apply Correction.accept projection_17_1
  intro i hi
  fin_cases i <;> (try norm_num [A17_1] at hi) <;> norm_num [Z17_1]

theorem correction_17_0 : Correction P17 A17_0 W17_0 A17_1 Z17_1 2 := by
  refine Correction.delete (z := Z17_0) (θ := (120894675034616925 / 634230064063395448)) (a := ⟨2, by decide⟩) projection_17_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A17_0]
  · norm_num [Z17_0]
  · norm_num [Z17_0, W17_0]
  · norm_num
  · norm_num
  · norm_num [mix, W17_0, Z17_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A17_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W17_0, Z17_0]
  · have htail := (correction_17_1).warm_congr (mix W17_0 Z17_0 (120894675034616925 / 634230064063395448)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A17_1] at hi) <;>
        norm_num [W17_1, mix, W17_0, Z17_0])
    simpa only [show A17_0 \ {⟨2, by decide⟩} = A17_1 by decide] using htail

theorem stage_17 (hc : IsCorralAt (realSet V17) (vector Y17)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V17) (vector Y17)
      (realSet V18) (vector Y18) 2 ∧
    IsCorralAt (realSet V18) (vector Y18) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V17) (vector Y17) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W17_0]
  · simpa only [show A17_0 = Finset.univ by decide] using correction_17_0

def P18 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, -256], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, -256]]
def A18_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W18_0 : Fin 8 → ℚ := ![(49451636 / 60416959), (82703594 / 3081264909), (955649 / 60416959), (109747499 / 1027088303), (1 / 129), (1 / 257), (40740584675 / 2003003441727), 0]
def Z18_0 : Fin 8 → ℚ := ![(13 / 17), (-497 / 9945), (1 / 65), (178 / 1105), (-332776 / 4703985), (-2097464 / 28114515), (212348449 / 1208924145), (8587 / 109395)]
def Q18_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W18_1 : Fin 8 → ℚ := ![(12667661227 / 15527158463), (18239494099 / 791885081613), (245268559 / 15527158463), (28914729046 / 263961693871), (128 / 33153), 0, (56161382447 / 2003003441727), (1 / 257)]
def Z18_1 : Fin 8 → ℚ := ![(3256665575189 / 3991887638641), (4683961608653 / 203586269570691), (63055679873 / 3991887638641), (7434940882202 / 67862089856897), (1974627801904 / 514953505384689), 0, (14451827432689 / 514953505384689), (15637673153 / 3991887638641)]
def Q18_1 : Fin 8 → ℚ := ![(1786221448285 / 3991887638641), (315777321381 / 3991887638641), (-770838994640 / 3991887638641), 0, (-210228816720 / 3991887638641), (-106731553104 / 3991887638641), 0, (-26994361680 / 3991887638641)]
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

def V19 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, -256]}
def Y19 : Fin 8 → ℚ := ![(1786221448285 / 3991887638641), (315777321381 / 3991887638641), (-770838994640 / 3991887638641), 0, (-210228816720 / 3991887638641), (-106731553104 / 3991887638641), 0, (-26994361680 / 3991887638641)]

theorem correction_18_1 : Correction P18 A18_1 W18_1 A18_1 Z18_1 1 := by
  apply Correction.accept projection_18_1
  intro i hi
  fin_cases i <;> (try norm_num [A18_1] at hi) <;> norm_num [Z18_1]

theorem correction_18_0 : Correction P18 A18_0 W18_0 A18_1 Z18_1 2 := by
  refine Correction.delete (z := Z18_0) (θ := (109395 / 2206859)) (a := ⟨5, by decide⟩) projection_18_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A18_0]
  · norm_num [Z18_0]
  · norm_num [Z18_0, W18_0]
  · norm_num
  · norm_num
  · norm_num [mix, W18_0, Z18_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A18_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W18_0, Z18_0]
  · have htail := (correction_18_1).warm_congr (mix W18_0 Z18_0 (109395 / 2206859)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A18_1] at hi) <;>
        norm_num [W18_1, mix, W18_0, Z18_0])
    simpa only [show A18_0 \ {⟨5, by decide⟩} = A18_1 by decide] using htail

theorem stage_18 (hc : IsCorralAt (realSet V18) (vector Y18)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V18) (vector Y18)
      (realSet V19) (vector Y19) 2 ∧
    IsCorralAt (realSet V19) (vector Y19) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V18) (vector Y18) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W18_0]
  · simpa only [show A18_0 = Finset.univ by decide] using correction_18_0

def P19 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, -128, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, -256], ![-2, -4, 1, -16, 1, 1, -128, 1]]
def A19_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W19_0 : Fin 8 → ℚ := ![(3256665575189 / 3991887638641), (4683961608653 / 203586269570691), (63055679873 / 3991887638641), (7434940882202 / 67862089856897), (1974627801904 / 514953505384689), (14451827432689 / 514953505384689), (15637673153 / 3991887638641), 0]
def Z19_0 : Fin 8 → ℚ := ![(13 / 17), (-497 / 9945), (1 / 65), (178 / 1105), (-332776 / 4703985), (43211 / 427635), (1 / 257), (2097464 / 28114515)]
def Q19_0 : Fin 8 → ℚ := ![(5 / 17), (-3 / 17), 0, 0, 0, 0, 0, 0]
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
def W19_1 : Fin 8 → ℚ := ![(2112617273 / 2597929237), (850381563 / 44164797029), (40981829 / 2597929237), (4955683058 / 44164797029), 0, (247973807 / 7793787711), (671950641029 / 171590628174613), (1974627801904 / 514771884523839)]
def Z19_1 : Fin 8 → ℚ := ![(90962169389 / 111867392041), (36433504439 / 1901745664697), (1764625337 / 111867392041), (213522762314 / 1901745664697), 0, (10677095051 / 335602176123), (1 / 257), (341533062896 / 86249759263611)]
def Q19_1 : Fin 8 → ℚ := ![(49151724085 / 111867392041), (7341278781 / 111867392041), (-20462396240 / 111867392041), 0, (-5580653520 / 111867392041), (-2833254864 / 111867392041), (-1427609040 / 111867392041), 0]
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

def V20 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, -128, -256], ![-2, -4, 1, -16, 1, 1, -128, 1]}
def Y20 : Fin 8 → ℚ := ![(49151724085 / 111867392041), (7341278781 / 111867392041), (-20462396240 / 111867392041), 0, (-5580653520 / 111867392041), (-2833254864 / 111867392041), (-1427609040 / 111867392041), 0]

theorem correction_19_1 : Correction P19 A19_1 W19_1 A19_1 Z19_1 1 := by
  apply Correction.accept projection_19_1
  intro i hi
  fin_cases i <;> (try norm_num [A19_1] at hi) <;> norm_num [Z19_1]

theorem correction_19_0 : Correction P19 A19_0 W19_0 A19_1 Z19_1 2 := by
  refine Correction.delete (z := Z19_0) (θ := (9000600349553670 / 175051150454103347)) (a := ⟨4, by decide⟩) projection_19_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A19_0]
  · norm_num [Z19_0]
  · norm_num [Z19_0, W19_0]
  · norm_num
  · norm_num
  · norm_num [mix, W19_0, Z19_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A19_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W19_0, Z19_0]
  · have htail := (correction_19_1).warm_congr (mix W19_0 Z19_0 (9000600349553670 / 175051150454103347)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A19_1] at hi) <;>
        norm_num [W19_1, mix, W19_0, Z19_0])
    simpa only [show A19_0 \ {⟨4, by decide⟩} = A19_1 by decide] using htail

theorem stage_19 (hc : IsCorralAt (realSet V19) (vector Y19)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V19) (vector Y19)
      (realSet V20) (vector Y20) 2 ∧
    IsCorralAt (realSet V20) (vector Y20) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V19) (vector Y19) C y n →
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
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W19_0]
  · simpa only [show A19_0 = Finset.univ by decide] using correction_19_0


end
end SPLP.CounterTwo.K8

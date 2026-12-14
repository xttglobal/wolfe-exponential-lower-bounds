/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part1

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P8 : Fin 6 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1]]
def A8_0 : Finset (Fin 6) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
def W8_0 : Fin 6 → ℚ := ![(185 / 202), (5535061865 / 345621662482), (2734536553 / 345621662482), (1358763881 / 345621662482), (982659769449 / 17453893955341), 0]
def Z8_0 : Fin 6 → ℚ := ![(56736972034646287 / 62495100550213160), (866733634485307 / 62495100550213160), (92081437905343 / 12499020110042632), (47422395225791 / 12499020110042632), (874203789079857 / 15623775137553290), (174265139776617 / 15623775137553290)]
def Q8_0 : Fin 8 → ℚ := ![(45220715003512541 / 62495100550213160), (6740891594475759 / 12499020110042632), (10671943910111303 / 62495100550213160), (-4708610941922745 / 12499020110042632), (-2425648060990505 / 12499020110042632), (1231482861733641 / 12499020110042632), (620514620253385 / 12499020110042632), (311464537014345 / 12499020110042632)]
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

def V9 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1]}
def Y9 : Fin 8 → ℚ := ![(45220715003512541 / 62495100550213160), (6740891594475759 / 12499020110042632), (10671943910111303 / 62495100550213160), (-4708610941922745 / 12499020110042632), (-2425648060990505 / 12499020110042632), (1231482861733641 / 12499020110042632), (620514620253385 / 12499020110042632), (311464537014345 / 12499020110042632)]

theorem correction_8_0 : Correction P8 A8_0 W8_0 A8_0 Z8_0 1 := by
  apply Correction.accept projection_8_0
  intro i hi
  fin_cases i <;> (try norm_num [A8_0] at hi) <;> norm_num [Z8_0]

theorem stage_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V8) (vector Y8)
      (realSet V9) (vector Y9) 1 ∧
    IsCorralAt (realSet V9) (vector Y9) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V8) (vector Y8) C y n →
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
    have hne : i ≠ (⟨5, by decide⟩ : Fin 6) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W8_0]
  · simpa only [show A8_0 = Finset.univ by decide] using correction_8_0

def P9 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, -32, 1, 1, -256], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, -256]]
def A9_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W9_0 : Fin 7 → ℚ := ![(56736972034646287 / 62495100550213160), (866733634485307 / 62495100550213160), (92081437905343 / 12499020110042632), (47422395225791 / 12499020110042632), (874203789079857 / 15623775137553290), (174265139776617 / 15623775137553290), 0]
def Z9_0 : Fin 7 → ℚ := ![(98 / 115), (-56047678 / 9268418445), (-126790526 / 9268418445), (-162574846 / 9268418445), (178122827 / 1853683689), (125254843 / 1853683689), (198638731 / 9268418445)]
def Q9_0 : Fin 8 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0, 0, 0]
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
def W9_1 : Fin 7 → ℚ := ![(55864166081037412 / 62212360593410285), (642470432724672 / 62212360593410285), (45094001089152 / 12442472118682057), 0, (3925062645750223 / 62212360593410285), (1318079452323263 / 62212360593410285), (47422395225791 / 12442472118682057)]
def Z9_1 : Fin 7 → ℚ := ![(577418335991069 / 643475310855295), (6452873870364 / 643475310855295), (426340864044 / 128695062171059), 0, (40832752119776 / 643475310855295), (13984029186256 / 643475310855295), (531123073522 / 128695062171059)]
def Q9_1 : Fin 8 → ℚ := ![(445304386262617 / 643475310855295), (62638087306833 / 128695062171059), (48962537077261 / 643475310855295), (-39323860884165 / 128695062171059), (-20257746516085 / 128695062171059), (10284702077397 / 128695062171059), (5182214225045 / 128695062171059), (-7803567724095 / 128695062171059)]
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

def V10 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, -256]}
def Y10 : Fin 8 → ℚ := ![(445304386262617 / 643475310855295), (62638087306833 / 128695062171059), (48962537077261 / 643475310855295), (-39323860884165 / 128695062171059), (-20257746516085 / 128695062171059), (10284702077397 / 128695062171059), (5182214225045 / 128695062171059), (-7803567724095 / 128695062171059)]

theorem correction_9_1 : Correction P9 A9_1 W9_1 A9_1 Z9_1 1 := by
  apply Correction.accept projection_9_1
  intro i hi
  fin_cases i <;> (try norm_num [A9_1] at hi) <;> norm_num [Z9_1]

theorem correction_9_0 : Correction P9 A9_0 W9_0 A9_1 Z9_1 2 := by
  refine Correction.delete (z := Z9_0) (θ := (439530602616801244114995 / 2471556872157885194949667)) (a := ⟨3, by decide⟩) projection_9_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A9_0]
  · norm_num [Z9_0]
  · norm_num [Z9_0, W9_0]
  · norm_num
  · norm_num
  · norm_num [mix, W9_0, Z9_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A9_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W9_0, Z9_0]
  · have htail := (correction_9_1).warm_congr (mix W9_0 Z9_0 (439530602616801244114995 / 2471556872157885194949667)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A9_1] at hi) <;>
        norm_num [W9_1, mix, W9_0, Z9_0])
    simpa only [show A9_0 \ {⟨3, by decide⟩} = A9_1 by decide] using htail

theorem stage_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V9) (vector Y9)
      (realSet V10) (vector Y10) 2 ∧
    IsCorralAt (realSet V10) (vector Y10) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V9) (vector Y9) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W9_0]
  · simpa only [show A9_0 = Finset.univ by decide] using correction_9_0

def P10 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, -32, 1, -128, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, -256], ![-2, -4, -8, 1, 1, -64, -128, 1]]
def A10_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W10_0 : Fin 7 → ℚ := ![(577418335991069 / 643475310855295), (6452873870364 / 643475310855295), (426340864044 / 128695062171059), (40832752119776 / 643475310855295), (13984029186256 / 643475310855295), (531123073522 / 128695062171059), 0]
def Z10_0 : Fin 7 → ℚ := ![(98 / 115), (-257368 / 21638331), (-2112632 / 108191655), (9763687 / 108191655), (6678007 / 108191655), (1 / 257), (650299384 / 27805255335)]
def Q10_0 : Fin 8 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0, 0, 0]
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
def W10_1 : Fin 7 → ℚ := ![(830556288388 / 932379873965), (6385324608 / 932379873965), 0, (62788389487 / 932379873965), (25670948447 / 932379873965), (50408772831431 / 12316551659102857), (41781404676312 / 12316551659102857)]
def Z10_1 : Fin 7 → ℚ := ![(1704549320126 / 1915731436555), (11666732116 / 1915731436555), 0, (129679030699 / 1915731436555), (53990410619 / 1915731436555), (1 / 257), (431335182632 / 98468595838927)]
def Q10_1 : Fin 8 → ℚ := ![(1282185087268 / 1915731436555), (171964170882 / 383146287311), (15092388694 / 1915731436555), (-97429306260 / 383146287311), (-50190854740 / 383146287311), (25481510868 / 383146287311), (-25679041960 / 383146287311), 0]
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

def V11 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, -256], ![-2, -4, -8, 1, 1, -64, -128, 1]}
def Y11 : Fin 8 → ℚ := ![(1282185087268 / 1915731436555), (171964170882 / 383146287311), (15092388694 / 1915731436555), (-97429306260 / 383146287311), (-50190854740 / 383146287311), (25481510868 / 383146287311), (-25679041960 / 383146287311), 0]

theorem correction_10_1 : Correction P10 A10_1 W10_1 A10_1 Z10_1 1 := by
  apply Correction.accept projection_10_1
  intro i hi
  fin_cases i <;> (try norm_num [A10_1] at hi) <;> norm_num [Z10_1]

theorem correction_10_0 : Correction P10 A10_0 W10_0 A10_1 Z10_1 2 := by
  refine Correction.delete (z := Z10_0) (θ := (11531630918762588205 / 79502957564904767527)) (a := ⟨2, by decide⟩) projection_10_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A10_0]
  · norm_num [Z10_0]
  · norm_num [Z10_0, W10_0]
  · norm_num
  · norm_num
  · norm_num [mix, W10_0, Z10_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A10_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W10_0, Z10_0]
  · have htail := (correction_10_1).warm_congr (mix W10_0 Z10_0 (11531630918762588205 / 79502957564904767527)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A10_1] at hi) <;>
        norm_num [W10_1, mix, W10_0, Z10_0])
    simpa only [show A10_0 \ {⟨2, by decide⟩} = A10_1 by decide] using htail

theorem stage_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V10) (vector Y10)
      (realSet V11) (vector Y11) 2 ∧
    IsCorralAt (realSet V11) (vector Y11) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V10) (vector Y10) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W10_0]
  · simpa only [show A10_0 = Finset.univ by decide] using correction_10_0

def P11 : Fin 7 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, -256], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, -8, 1, 1, -64, 1, -256]]
def A11_0 : Finset (Fin 7) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
def W11_0 : Fin 7 → ℚ := ![(1704549320126 / 1915731436555), (11666732116 / 1915731436555), (129679030699 / 1915731436555), (53990410619 / 1915731436555), (1 / 257), (431335182632 / 98468595838927), 0]
def Z11_0 : Fin 7 → ℚ := ![(98 / 115), (-18164 / 838695), (67499 / 838695), (43579 / 838695), (-235409327 / 9268418445), (7145524 / 215544615), (1056316 / 36063885)]
def Q11_0 : Fin 8 → ℚ := ![(64 / 115), (6 / 23), (-38 / 115), 0, 0, 0, 0, 0]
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
def W11_1 : Fin 7 → ℚ := ![(435610566952357 / 492342979194635), (1183520542842 / 492342979194635), (34164001549738 / 492342979194635), (15430732489178 / 492342979194635), 0, (807685244793 / 98468595838927), (1 / 257)]
def Z11_1 : Fin 7 → ℚ := ![(112433802937480649 / 127097625566626945), (291917923202994 / 127097625566626945), (8825658778919816 / 127097625566626945), (3995080860983896 / 127097625566626945), 0, (208451820956151 / 25419525113325389), (101781192251767 / 25419525113325389)]
def Q11_1 : Fin 8 → ℚ := ![(83106157679188057 / 127097625566626945), (10755702484179093 / 25419525113325389), (-4876778095689719 / 127097625566626945), (-5580235673892165 / 25419525113325389), (-2874666862308085 / 25419525113325389), (1459446253171797 / 25419525113325389), (-1470759790018090 / 25419525113325389), (-738241295378730 / 25419525113325389)]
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

def V12 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, 1, 1], ![-2, -4, -8, -16, 1, 1, 1, 1], ![-2, -4, -8, 1, -32, 1, 1, 1], ![-2, -4, -8, 1, 1, -64, -128, 1], ![-2, -4, -8, 1, 1, -64, 1, -256]}
def Y12 : Fin 8 → ℚ := ![(83106157679188057 / 127097625566626945), (10755702484179093 / 25419525113325389), (-4876778095689719 / 127097625566626945), (-5580235673892165 / 25419525113325389), (-2874666862308085 / 25419525113325389), (1459446253171797 / 25419525113325389), (-1470759790018090 / 25419525113325389), (-738241295378730 / 25419525113325389)]

theorem correction_11_1 : Correction P11 A11_1 W11_1 A11_1 Z11_1 1 := by
  apply Correction.accept projection_11_1
  intro i hi
  fin_cases i <;> (try norm_num [A11_1] at hi) <;> norm_num [Z11_1]

theorem correction_11_0 : Correction P11 A11_0 W11_0 A11_1 Z11_1 2 := by
  refine Correction.delete (z := Z11_0) (θ := (36063885 / 271473212)) (a := ⟨4, by decide⟩) projection_11_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A11_0]
  · norm_num [Z11_0]
  · norm_num [Z11_0, W11_0]
  · norm_num
  · norm_num
  · norm_num [mix, W11_0, Z11_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A11_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W11_0, Z11_0]
  · have htail := (correction_11_1).warm_congr (mix W11_0 Z11_0 (36063885 / 271473212)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A11_1] at hi) <;>
        norm_num [W11_1, mix, W11_0, Z11_0])
    simpa only [show A11_0 \ {⟨4, by decide⟩} = A11_1 by decide] using htail

theorem stage_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V11) (vector Y11)
      (realSet V12) (vector Y12) 2 ∧
    IsCorralAt (realSet V12) (vector Y12) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V11) (vector Y11) C y n →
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
    have hne : i ≠ (⟨6, by decide⟩ : Fin 7) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W11_0]
  · simpa only [show A11_0 = Finset.univ by decide] using correction_11_0


end
end SPLP.CounterTwo.K8

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part5

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P24 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, -256], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, -256]]
def A24_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W24_0 : Fin 8 → ℚ := ![(670095926128 / 848271502257), (4420643614 / 282757167419), (35096517206 / 282757167419), (209801765746 / 9330986524827), (373107862940 / 9330986524827), (1 / 257), (856231973194 / 218005776080049), 0]
def Z24_0 : Fin 8 → ℚ := ![(2 / 3), (214043 / 13856950), (63379 / 554278), (-51905131 / 457279350), (39609203 / 228639675), (-20239398407 / 153133154450), (1494870497 / 10683708450), (81071001 / 595848850)]
def Q24_0 : Fin 8 → ℚ := ![0, (145197 / 2771390), (-16133 / 554278), (-8541 / 554278), 0, (-11169 / 2771390), 0, 0]
theorem point_24_0 : point P24 A24_0 Z24_0 = Q24_0 := by
  funext r
  fin_cases r <;> norm_num [point, P24, A24_0, Z24_0, Q24_0]
theorem projection_24_0 : Projection P24 A24_0 Z24_0 := by
  apply projection_of_point P24 A24_0 Z24_0 Q24_0
  · norm_num [A24_0, Z24_0]
  · exact point_24_0
  · intro i hi
    fin_cases i <;> (try norm_num [A24_0] at hi) <;>
      norm_num [P24, Q24_0, dot, Fin.sum_univ_succ]

def A24_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W24_1 : Fin 8 → ℚ := ![(171446007998396 / 218005776080049), (1135715859629 / 72668592026683), (8999485844917 / 72668592026683), (44592640065395 / 2398063536880539), (105027200621482 / 2398063536880539), 0, (1704087766951 / 218005776080049), (1 / 257)]
def Z24_1 : Fin 8 → ℚ := ![(44066235925686772 / 56034402257721093), (291914594820283 / 18678134085907031), (2313131534628419 / 18678134085907031), (11451670963956805 / 616378424834932023), (27005173294663334 / 616378424834932023), 0, (438004182502907 / 56034402257721093), (72982336800553 / 18678134085907031)]
def Q24_1 : Fin 8 → ℚ := ![(6709967753872710 / 18678134085907031), (-173891145975894 / 18678134085907031), (-2140049725748740 / 18678134085907031), (-1132967501866980 / 18678134085907031), 0, (-296314577411364 / 18678134085907031), (-156045761717970 / 18678134085907031), (-78326471835090 / 18678134085907031)]
theorem point_24_1 : point P24 A24_1 Z24_1 = Q24_1 := by
  funext r
  fin_cases r <;> norm_num [point, P24, A24_1, Z24_1, Q24_1]
theorem projection_24_1 : Projection P24 A24_1 Z24_1 := by
  apply projection_of_point P24 A24_1 Z24_1 Q24_1
  · norm_num [A24_1, Z24_1]
  · exact point_24_1
  · intro i hi
    fin_cases i <;> (try norm_num [A24_1] at hi) <;>
      norm_num [P24, Q24_1, dot, Fin.sum_univ_succ]

def V25 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, -256]}
def Y25 : Fin 8 → ℚ := ![(6709967753872710 / 18678134085907031), (-173891145975894 / 18678134085907031), (-2140049725748740 / 18678134085907031), (-1132967501866980 / 18678134085907031), 0, (-296314577411364 / 18678134085907031), (-156045761717970 / 18678134085907031), (-78326471835090 / 18678134085907031)]

theorem correction_24_1 : Correction P24 A24_1 W24_1 A24_1 Z24_1 1 := by
  apply Correction.accept projection_24_1
  intro i hi
  fin_cases i <;> (try norm_num [A24_1] at hi) <;> norm_num [Z24_1]

theorem correction_24_0 : Correction P24 A24_0 W24_0 A24_1 Z24_1 2 := by
  refine Correction.delete (z := Z24_0) (θ := (595848850 / 20835247257)) (a := ⟨5, by decide⟩) projection_24_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A24_0]
  · norm_num [Z24_0]
  · norm_num [Z24_0, W24_0]
  · norm_num
  · norm_num
  · norm_num [mix, W24_0, Z24_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A24_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W24_0, Z24_0]
  · have htail := (correction_24_1).warm_congr (mix W24_0 Z24_0 (595848850 / 20835247257)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A24_1] at hi) <;>
        norm_num [W24_1, mix, W24_0, Z24_0])
    simpa only [show A24_0 \ {⟨5, by decide⟩} = A24_1 by decide] using htail

theorem stage_24 (hc : IsCorralAt (realSet V24) (vector Y24)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V24) (vector Y24)
      (realSet V25) (vector Y25) 2 ∧
    IsCorralAt (realSet V25) (vector Y25) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V24) (vector Y24) C y n →
      C = realSet V25 ∧ y = vector Y25 ∧ n = 2 := by
  have hinj : Function.Injective P24 := by decide
  apply stage P24 V24 V25 Y24 Y25 (P24 (⟨7, by decide⟩ : Fin 8)) W24_0 Z24_1 A24_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y24, P24]
  · norm_num [dot, P24, Y24, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W24_0]
  · norm_num [W24_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P24, W24_0, Y24, Fin.sum_univ_succ]
  · exact point_24_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W24_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W24_0]
  · simpa only [show A24_0 = Finset.univ by decide] using correction_24_0

def P25 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, -32, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, -256], ![-2, 1, 1, 1, -32, 1, 1, 1]]
def A25_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W25_0 : Fin 8 → ℚ := ![(44066235925686772 / 56034402257721093), (291914594820283 / 18678134085907031), (2313131534628419 / 18678134085907031), (11451670963956805 / 616378424834932023), (27005173294663334 / 616378424834932023), (438004182502907 / 56034402257721093), (72982336800553 / 18678134085907031), 0]
def Z25_0 : Fin 8 → ℚ := ![(2 / 3), (214043 / 13856950), (63379 / 554278), (-51905131 / 457279350), (39609203 / 228639675), (1 / 129), (1 / 257), (20239398407 / 153133154450)]
def Q25_0 : Fin 8 → ℚ := ![0, (145197 / 2771390), (-16133 / 554278), (-8541 / 554278), 0, (-11169 / 2771390), 0, 0]
theorem point_25_0 : point P25 A25_0 Z25_0 = Q25_0 := by
  funext r
  fin_cases r <;> norm_num [point, P25, A25_0, Z25_0, Q25_0]
theorem projection_25_0 : Projection P25 A25_0 Z25_0 := by
  apply projection_of_point P25 A25_0 Z25_0 Q25_0
  · norm_num [A25_0, Z25_0]
  · exact point_25_0
  · intro i hi
    fin_cases i <;> (try norm_num [A25_0] at hi) <;>
      norm_num [P25, Q25_0, dot, Fin.sum_univ_succ]

def A25_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W25_1 : Fin 8 → ℚ := ![(228337576 / 296707719), (1543184 / 98902573), (12116152 / 98902573), 0, (6133664 / 98902573), (1427781023 / 182870857477), (25509558551 / 6532416044077), (673627703762165 / 36235311796495119)]
def Z25_1 : Fin 8 → ℚ := ![(14325421904 / 18633350651), (290715838 / 18633350651), (2281565174 / 18633350651), 0, (1155271918 / 18633350651), (1 / 129), (1 / 257), (12048726109715 / 617751474132603)]
def Q25_1 : Fin 8 → ℚ := ![(5709564410 / 18633350651), (-4413999 / 18633350651), (-1900735915 / 18633350651), (-1006271955 / 18633350651), (-519051310 / 18633350651), (-263178819 / 18633350651), 0, 0]
theorem point_25_1 : point P25 A25_1 Z25_1 = Q25_1 := by
  funext r
  fin_cases r <;> norm_num [point, P25, A25_1, Z25_1, Q25_1]
theorem projection_25_1 : Projection P25 A25_1 Z25_1 := by
  apply projection_of_point P25 A25_1 Z25_1 Q25_1
  · norm_num [A25_1, Z25_1]
  · exact point_25_1
  · intro i hi
    fin_cases i <;> (try norm_num [A25_1] at hi) <;>
      norm_num [P25, Q25_1, dot, Fin.sum_univ_succ]

def V26 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, -256], ![-2, 1, 1, 1, -32, 1, 1, 1]}
def Y26 : Fin 8 → ℚ := ![(5709564410 / 18633350651), (-4413999 / 18633350651), (-1900735915 / 18633350651), (-1006271955 / 18633350651), (-519051310 / 18633350651), (-263178819 / 18633350651), 0, 0]

theorem correction_25_1 : Correction P25 A25_1 W25_1 A25_1 Z25_1 1 := by
  apply Correction.accept projection_25_1
  intro i hi
  fin_cases i <;> (try norm_num [A25_1] at hi) <;> norm_num [Z25_1]

theorem correction_25_0 : Correction P25 A25_0 W25_0 A25_1 Z25_1 2 := by
  refine Correction.delete (z := Z25_0) (θ := (9334425409647132296750 / 66363307560504173348283)) (a := ⟨3, by decide⟩) projection_25_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A25_0]
  · norm_num [Z25_0]
  · norm_num [Z25_0, W25_0]
  · norm_num
  · norm_num
  · norm_num [mix, W25_0, Z25_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A25_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W25_0, Z25_0]
  · have htail := (correction_25_1).warm_congr (mix W25_0 Z25_0 (9334425409647132296750 / 66363307560504173348283)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A25_1] at hi) <;>
        norm_num [W25_1, mix, W25_0, Z25_0])
    simpa only [show A25_0 \ {⟨3, by decide⟩} = A25_1 by decide] using htail

theorem stage_25 (hc : IsCorralAt (realSet V25) (vector Y25)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V25) (vector Y25)
      (realSet V26) (vector Y26) 2 ∧
    IsCorralAt (realSet V26) (vector Y26) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V25) (vector Y25) C y n →
      C = realSet V26 ∧ y = vector Y26 ∧ n = 2 := by
  have hinj : Function.Injective P25 := by decide
  apply stage P25 V25 V26 Y25 Y26 (P25 (⟨7, by decide⟩ : Fin 8)) W25_0 Z25_1 A25_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y25, P25]
  · norm_num [dot, P25, Y25, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W25_0]
  · norm_num [W25_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P25, W25_0, Y25, Fin.sum_univ_succ]
  · exact point_25_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W25_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W25_0]
  · simpa only [show A25_0 = Finset.univ by decide] using correction_25_0

def P26 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, -256], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256]]
def A26_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W26_0 : Fin 8 → ℚ := ![(14325421904 / 18633350651), (290715838 / 18633350651), (2281565174 / 18633350651), (1155271918 / 18633350651), (1 / 129), (1 / 257), (12048726109715 / 617751474132603), 0]
def Z26_0 : Fin 8 → ℚ := ![(2 / 3), (214043 / 13856950), (63379 / 554278), (33107 / 554278), (-2079494183 / 19663012050), (-12882339317 / 117520792950), (620751875056 / 2526697048425), (51905131 / 457279350)]
def Q26_0 : Fin 8 → ℚ := ![0, (145197 / 2771390), (-16133 / 554278), (-8541 / 554278), 0, (-11169 / 2771390), 0, 0]
theorem point_26_0 : point P26 A26_0 Z26_0 = Q26_0 := by
  funext r
  fin_cases r <;> norm_num [point, P26, A26_0, Z26_0, Q26_0]
theorem projection_26_0 : Projection P26 A26_0 Z26_0 := by
  apply projection_of_point P26 A26_0 Z26_0 Q26_0
  · norm_num [A26_0, Z26_0]
  · exact point_26_0
  · intro i hi
    fin_cases i <;> (try norm_num [A26_0] at hi) <;>
      norm_num [P26, Q26_0, dot, Fin.sum_univ_succ]

def A26_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W26_1 : Fin 8 → ℚ := ![(3664866519828 / 4788771117307), (74688477965 / 4788771117307), (585032553493 / 4788771117307), (296532199901 / 4788771117307), (128 / 33153), 0, (16838255112173 / 617751474132603), (1 / 257)]
def Z26_1 : Fin 8 → ℚ := ![(941971297052796 / 1230865079333399), (19197269765275 / 1230865079333399), (150370621180451 / 1230865079333399), (76217788755307 / 1230865079333399), (610904003774126 / 158781595234008471), 0, (4330080153431131 / 158781595234008471), (4805899810537 / 1230865079333399)]
def Q26_1 : Fin 8 → ℚ := ![(364183732491590 / 1230865079333399), (1936680828234 / 1230865079333399), (-122470511290660 / 1230865079333399), (-64837329506820 / 1230865079333399), (-33107612044690 / 1230865079333399), (-16957455409476 / 1230865079333399), 0, (-4251171974610 / 1230865079333399)]
theorem point_26_1 : point P26 A26_1 Z26_1 = Q26_1 := by
  funext r
  fin_cases r <;> norm_num [point, P26, A26_1, Z26_1, Q26_1]
theorem projection_26_1 : Projection P26 A26_1 Z26_1 := by
  apply projection_of_point P26 A26_1 Z26_1 Q26_1
  · norm_num [A26_1, Z26_1]
  · exact point_26_1
  · intro i hi
    fin_cases i <;> (try norm_num [A26_1] at hi) <;>
      norm_num [P26, Q26_1, dot, Fin.sum_univ_succ]

def V27 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256]}
def Y27 : Fin 8 → ℚ := ![(364183732491590 / 1230865079333399), (1936680828234 / 1230865079333399), (-122470511290660 / 1230865079333399), (-64837329506820 / 1230865079333399), (-33107612044690 / 1230865079333399), (-16957455409476 / 1230865079333399), 0, (-4251171974610 / 1230865079333399)]

theorem correction_26_1 : Correction P26 A26_1 W26_1 A26_1 Z26_1 1 := by
  apply Correction.accept projection_26_1
  intro i hi
  fin_cases i <;> (try norm_num [A26_1] at hi) <;> norm_num [Z26_1]

theorem correction_26_0 : Correction P26 A26_0 W26_0 A26_1 Z26_1 2 := by
  refine Correction.delete (z := Z26_0) (θ := (457279350 / 13339618667)) (a := ⟨5, by decide⟩) projection_26_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A26_0]
  · norm_num [Z26_0]
  · norm_num [Z26_0, W26_0]
  · norm_num
  · norm_num
  · norm_num [mix, W26_0, Z26_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A26_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W26_0, Z26_0]
  · have htail := (correction_26_1).warm_congr (mix W26_0 Z26_0 (457279350 / 13339618667)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A26_1] at hi) <;>
        norm_num [W26_1, mix, W26_0, Z26_0])
    simpa only [show A26_0 \ {⟨5, by decide⟩} = A26_1 by decide] using htail

theorem stage_26 (hc : IsCorralAt (realSet V26) (vector Y26)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V26) (vector Y26)
      (realSet V27) (vector Y27) 2 ∧
    IsCorralAt (realSet V27) (vector Y27) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V26) (vector Y26) C y n →
      C = realSet V27 ∧ y = vector Y27 ∧ n = 2 := by
  have hinj : Function.Injective P26 := by decide
  apply stage P26 V26 V27 Y26 Y27 (P26 (⟨7, by decide⟩ : Fin 8)) W26_0 Z26_1 A26_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y26, P26]
  · norm_num [dot, P26, Y26, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W26_0]
  · norm_num [W26_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P26, W26_0, Y26, Fin.sum_univ_succ]
  · exact point_26_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W26_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W26_0]
  · simpa only [show A26_0 = Finset.univ by decide] using correction_26_0

def P27 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, -128, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256], ![-2, -4, 1, 1, 1, 1, -128, 1]]
def A27_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W27_0 : Fin 8 → ℚ := ![(941971297052796 / 1230865079333399), (19197269765275 / 1230865079333399), (150370621180451 / 1230865079333399), (76217788755307 / 1230865079333399), (610904003774126 / 158781595234008471), (4330080153431131 / 158781595234008471), (4805899810537 / 1230865079333399), 0]
def Z27_0 : Fin 8 → ℚ := ![(50519301 / 68351009), (1 / 65), (1 / 9), (1 / 17), (-1078892780824 / 29229283733715), (1982129743504 / 29229283733715), (266632 / 68351009), (27708260473 / 679750784505)]
def Q27_0 : Fin 8 → ℚ := ![(14855885 / 68351009), (-8913531 / 68351009), 0, 0, (-1350535 / 68351009), 0, 0, (-173415 / 68351009)]
theorem point_27_0 : point P27 A27_0 Z27_0 = Q27_0 := by
  funext r
  fin_cases r <;> norm_num [point, P27, A27_0, Z27_0, Q27_0]
theorem projection_27_0 : Projection P27 A27_0 Z27_0 := by
  apply projection_of_point P27 A27_0 Z27_0 Q27_0
  · norm_num [A27_0, Z27_0]
  · exact point_27_0
  · intro i hi
    fin_cases i <;> (try norm_num [A27_0] at hi) <;>
      norm_num [P27, Q27_0, dot, Fin.sum_univ_succ]

def A27_1 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W27_1 : Fin 8 → ℚ := ![(20185226578791489 / 26461283539692241), (412175765086529 / 26461283539692241), (9615212195104427 / 79383850619076723), (1630799299603313 / 26461283539692241), 0, (822884935519572 / 26461283539692241), (103308895027508 / 26461283539692241), (305452001887063 / 79383850619076723)]
def Z27_1 : Fin 8 → ℚ := ![(434645706170846301 / 569808160386345269), (8875479938329021 / 569808160386345269), (207023916955732543 / 1709424481159035807), (35114571075763117 / 569808160386345269), 0, (17719588325040348 / 569808160386345269), (2217630657514612 / 569808160386345269), (6681635700823067 / 1709424481159035807)]
def Q27_1 : Fin 8 → ℚ := ![(164320797739848365 / 569808160386345269), (-6318015778374771 / 569808160386345269), (-51263590480852360 / 569808160386345269), (-27139547901627720 / 569808160386345269), (-14938254339986215 / 569808160386345269), (-7098035605041096 / 569808160386345269), (-3576529568431560 / 569808160386345269), (-122918594910015 / 569808160386345269)]
theorem point_27_1 : point P27 A27_1 Z27_1 = Q27_1 := by
  funext r
  fin_cases r <;> norm_num [point, P27, A27_1, Z27_1, Q27_1]
theorem projection_27_1 : Projection P27 A27_1 Z27_1 := by
  apply projection_of_point P27 A27_1 Z27_1 Q27_1
  · norm_num [A27_1, Z27_1]
  · exact point_27_1
  · intro i hi
    fin_cases i <;> (try norm_num [A27_1] at hi) <;>
      norm_num [P27, Q27_1, dot, Fin.sum_univ_succ]

def V28 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256], ![-2, -4, 1, 1, 1, 1, -128, 1]}
def Y28 : Fin 8 → ℚ := ![(164320797739848365 / 569808160386345269), (-6318015778374771 / 569808160386345269), (-51263590480852360 / 569808160386345269), (-27139547901627720 / 569808160386345269), (-14938254339986215 / 569808160386345269), (-7098035605041096 / 569808160386345269), (-3576529568431560 / 569808160386345269), (-122918594910015 / 569808160386345269)]

theorem correction_27_1 : Correction P27 A27_1 W27_1 A27_1 Z27_1 1 := by
  apply Correction.accept projection_27_1
  intro i hi
  fin_cases i <;> (try norm_num [A27_1] at hi) <;> norm_num [Z27_1]

theorem correction_27_0 : Correction P27 A27_0 W27_0 A27_1 Z27_1 2 := by
  refine Correction.delete (z := Z27_0) (θ := (69210412637117938220119605 / 733196136767700047885089993)) (a := ⟨4, by decide⟩) projection_27_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A27_0]
  · norm_num [Z27_0]
  · norm_num [Z27_0, W27_0]
  · norm_num
  · norm_num
  · norm_num [mix, W27_0, Z27_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A27_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W27_0, Z27_0]
  · have htail := (correction_27_1).warm_congr (mix W27_0 Z27_0 (69210412637117938220119605 / 733196136767700047885089993)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A27_1] at hi) <;>
        norm_num [W27_1, mix, W27_0, Z27_0])
    simpa only [show A27_0 \ {⟨4, by decide⟩} = A27_1 by decide] using htail

theorem stage_27 (hc : IsCorralAt (realSet V27) (vector Y27)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V27) (vector Y27)
      (realSet V28) (vector Y28) 2 ∧
    IsCorralAt (realSet V28) (vector Y28) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V27) (vector Y27) C y n →
      C = realSet V28 ∧ y = vector Y28 ∧ n = 2 := by
  have hinj : Function.Injective P27 := by decide
  apply stage P27 V27 V28 Y27 Y28 (P27 (⟨7, by decide⟩ : Fin 8)) W27_0 Z27_1 A27_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y27, P27]
  · norm_num [dot, P27, Y27, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W27_0]
  · norm_num [W27_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P27, W27_0, Y27, Fin.sum_univ_succ]
  · exact point_27_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W27_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W27_0]
  · simpa only [show A27_0 = Finset.univ by decide] using correction_27_0


end
end SPLP.CounterTwo.K8

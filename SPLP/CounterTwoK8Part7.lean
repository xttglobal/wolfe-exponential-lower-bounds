/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part6

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def P28 : Fin 8 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1]]
def A28_0 : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
def W28_0 : Fin 8 → ℚ := ![(434645706170846301 / 569808160386345269), (8875479938329021 / 569808160386345269), (207023916955732543 / 1709424481159035807), (35114571075763117 / 569808160386345269), (17719588325040348 / 569808160386345269), (2217630657514612 / 569808160386345269), (6681635700823067 / 1709424481159035807), 0]
def Z28_0 : Fin 8 → ℚ := ![(2 / 3), (26147272029008 / 1694546237365075), (23077977822392 / 203345548483809), (4032388225472 / 67781849494603), (1 / 33), (263544740486 / 67781849494603), (788043864094 / 203345548483809), (5975301735994486 / 55920025833047475)]
def Q28_0 : Fin 8 → ℚ := ![0, (13068755753157 / 338909247473015), (-1452083972573 / 67781849494603), (-768750338421 / 67781849494603), 0, (-1005288904089 / 338909247473015), (-101308184133 / 67781849494603), (50851189701 / 67781849494603)]
theorem point_28_0 : point P28 A28_0 Z28_0 = Q28_0 := by
  funext r
  fin_cases r <;> norm_num [point, P28, A28_0, Z28_0, Q28_0]
theorem projection_28_0 : Projection P28 A28_0 Z28_0 := by
  apply projection_of_point P28 A28_0 Z28_0 Q28_0
  · norm_num [A28_0, Z28_0]
  · exact point_28_0
  · intro i hi
    fin_cases i <;> (try norm_num [A28_0] at hi) <;>
      norm_num [P28, Q28_0, dot, Fin.sum_univ_succ]

def V29 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1]}
def Y29 : Fin 8 → ℚ := ![0, (13068755753157 / 338909247473015), (-1452083972573 / 67781849494603), (-768750338421 / 67781849494603), 0, (-1005288904089 / 338909247473015), (-101308184133 / 67781849494603), (50851189701 / 67781849494603)]

theorem correction_28_0 : Correction P28 A28_0 W28_0 A28_0 Z28_0 1 := by
  apply Correction.accept projection_28_0
  intro i hi
  fin_cases i <;> (try norm_num [A28_0] at hi) <;> norm_num [Z28_0]

theorem stage_28 (hc : IsCorralAt (realSet V28) (vector Y28)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V28) (vector Y28)
      (realSet V29) (vector Y29) 1 ∧
    IsCorralAt (realSet V29) (vector Y29) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V28) (vector Y28) C y n →
      C = realSet V29 ∧ y = vector Y29 ∧ n = 1 := by
  have hinj : Function.Injective P28 := by decide
  apply stage P28 V28 V29 Y28 Y29 (P28 (⟨7, by decide⟩ : Fin 8)) W28_0 Z28_0 A28_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y28, P28]
  · norm_num [dot, P28, Y28, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W28_0]
  · norm_num [W28_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P28, W28_0, Y28, Fin.sum_univ_succ]
  · exact point_28_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W28_0]
  · intro i hi
    have hne : i ≠ (⟨7, by decide⟩ : Fin 8) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W28_0]
  · simpa only [show A28_0 = Finset.univ by decide] using correction_28_0

def P29 : Fin 9 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, 1, 1, 1, 1, 1, -128, -256], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, -32, 1, 1, -256]]
def A29_0 : Finset (Fin 9) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩}
def W29_0 : Fin 9 → ℚ := ![(2 / 3), (26147272029008 / 1694546237365075), (23077977822392 / 203345548483809), (4032388225472 / 67781849494603), (1 / 33), (263544740486 / 67781849494603), (788043864094 / 203345548483809), (5975301735994486 / 55920025833047475), 0]
def Z29_0 : Fin 9 → ℚ := ![(2 / 3), (1 / 65), (1 / 9), (1 / 17), (30093872 / 1208924145), (-166928 / 109902195), (1018883 / 109902195), (517246 / 4703985), (594563 / 109902195)]
def Q29_0 : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0]
theorem point_29_0 : point P29 A29_0 Z29_0 = Q29_0 := by
  funext r
  fin_cases r <;> norm_num [point, P29, A29_0, Z29_0, Q29_0]
theorem projection_29_0 : Projection P29 A29_0 Z29_0 := by
  apply projection_of_point P29 A29_0 Z29_0 Q29_0
  · norm_num [A29_0, Z29_0]
  · exact point_29_0
  · intro i hi
    fin_cases i <;> (try norm_num [A29_0] at hi) <;>
      norm_num [P29, Q29_0, dot, Fin.sum_univ_succ]

def A29_1 : Finset (Fin 9) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩}
def W29_1 : Fin 9 → ℚ := ![(2 / 3), (13038793005499 / 846815939449475), (11358826428241 / 101617912733937), (1998856104451 / 33872637577979), (29524149359960 / 1117797040073307), 0, (788066490521 / 101617912733937), (3048427386481658 / 27944926001832675), (131772370243 / 33872637577979)]
def Z29_1 : Fin 9 → ℚ := ![(2 / 3), (26091653064323 / 1694546237365075), (22729844302697 / 203345548483809), (3999863640587 / 67781849494603), (59076510314032 / 2236801033321899), 0, (1576983547057 / 203345548483809), (6100172660361466 / 55920025833047475), (263798156987 / 67781849494603)]
def Q29_1 : Fin 8 → ℚ := ![0, (3669150721392 / 338909247473015), (-407683413488 / 67781849494603), (-215832395376 / 67781849494603), 0, (-282242363184 / 338909247473015), (-28443028848 / 67781849494603), (-14276851056 / 67781849494603)]
theorem point_29_1 : point P29 A29_1 Z29_1 = Q29_1 := by
  funext r
  fin_cases r <;> norm_num [point, P29, A29_1, Z29_1, Q29_1]
theorem projection_29_1 : Projection P29 A29_1 Z29_1 := by
  apply projection_of_point P29 A29_1 Z29_1 Q29_1
  · norm_num [A29_1, Z29_1]
  · exact point_29_1
  · intro i hi
    fin_cases i <;> (try norm_num [A29_1] at hi) <;>
      norm_num [P29, Q29_1, dot, Fin.sum_univ_succ]

def V30 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, -32, 1, 1, -256]}
def Y30 : Fin 8 → ℚ := ![0, (3669150721392 / 338909247473015), (-407683413488 / 67781849494603), (-215832395376 / 67781849494603), 0, (-282242363184 / 338909247473015), (-28443028848 / 67781849494603), (-14276851056 / 67781849494603)]

theorem correction_29_1 : Correction P29 A29_1 W29_1 A29_1 Z29_1 1 := by
  apply Correction.accept projection_29_1
  intro i hi
  fin_cases i <;> (try norm_num [A29_1] at hi) <;> norm_num [Z29_1]

theorem correction_29_0 : Correction P29 A29_0 W29_0 A29_1 Z29_1 2 := by
  refine Correction.delete (z := Z29_0) (θ := (14482072730058383385 / 20139417016275928177)) (a := ⟨5, by decide⟩) projection_29_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A29_0]
  · norm_num [Z29_0]
  · norm_num [Z29_0, W29_0]
  · norm_num
  · norm_num
  · norm_num [mix, W29_0, Z29_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A29_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W29_0, Z29_0]
  · have htail := (correction_29_1).warm_congr (mix W29_0 Z29_0 (14482072730058383385 / 20139417016275928177)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A29_1] at hi) <;>
        norm_num [W29_1, mix, W29_0, Z29_0])
    simpa only [show A29_0 \ {⟨5, by decide⟩} = A29_1 by decide] using htail

theorem stage_29 (hc : IsCorralAt (realSet V29) (vector Y29)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V29) (vector Y29)
      (realSet V30) (vector Y30) 2 ∧
    IsCorralAt (realSet V30) (vector Y30) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V29) (vector Y29) C y n →
      C = realSet V30 ∧ y = vector Y30 ∧ n = 2 := by
  have hinj : Function.Injective P29 := by decide
  apply stage P29 V29 V30 Y29 Y30 (P29 (⟨8, by decide⟩ : Fin 9)) W29_0 Z29_1 A29_1 2 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y29, P29]
  · norm_num [dot, P29, Y29, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W29_0]
  · norm_num [W29_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P29, W29_0, Y29, Fin.sum_univ_succ]
  · exact point_29_1
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W29_0]
  · intro i hi
    have hne : i ≠ (⟨8, by decide⟩ : Fin 9) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W29_0]
  · simpa only [show A29_0 = Finset.univ by decide] using correction_29_0

def P30 : Fin 9 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, -32, 1, 1, -256], ![-2, -4, 1, 1, -32, 1, 1, 1]]
def A30_0 : Finset (Fin 9) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩}
def W30_0 : Fin 9 → ℚ := ![(2 / 3), (26091653064323 / 1694546237365075), (22729844302697 / 203345548483809), (3999863640587 / 67781849494603), (59076510314032 / 2236801033321899), (1576983547057 / 203345548483809), (6100172660361466 / 55920025833047475), (263798156987 / 67781849494603), 0]
def Z30_0 : Fin 9 → ℚ := ![(2 / 3), (1 / 65), (1 / 9), (1 / 17), (109952 / 4703985), (1 / 129), (517246 / 4703985), (1 / 257), (333856 / 109902195)]
def Q30_0 : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0]
theorem point_30_0 : point P30 A30_0 Z30_0 = Q30_0 := by
  funext r
  fin_cases r <;> norm_num [point, P30, A30_0, Z30_0, Q30_0]
theorem projection_30_0 : Projection P30 A30_0 Z30_0 := by
  apply projection_of_point P30 A30_0 Z30_0 Q30_0
  · norm_num [A30_0, Z30_0]
  · exact point_30_0
  · intro i hi
    fin_cases i <;> (try norm_num [A30_0] at hi) <;>
      norm_num [P30, Q30_0, dot, Fin.sum_univ_succ]

def V31 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, 1, -64, 1, 1], ![-2, -4, -8, 1, 1, 1, 1, 1], ![-2, -4, 1, -16, 1, 1, 1, 1], ![-2, 1, 1, 1, -32, 1, 1, 1], ![-2, -4, 1, 1, 1, 1, -128, 1], ![-2, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, 1, 1, -32, 1, 1, -256], ![-2, -4, 1, 1, -32, 1, 1, 1]}
def Y31 : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0]

theorem correction_30_0 : Correction P30 A30_0 W30_0 A30_0 Z30_0 1 := by
  apply Correction.accept projection_30_0
  intro i hi
  fin_cases i <;> (try norm_num [A30_0] at hi) <;> norm_num [Z30_0]

theorem stage_30 (hc : IsCorralAt (realSet V30) (vector Y30)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V30) (vector Y30)
      (realSet V31) (vector Y31) 1 ∧
    IsCorralAt (realSet V31) (vector Y31) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V30) (vector Y30) C y n →
      C = realSet V31 ∧ y = vector Y31 ∧ n = 1 := by
  have hinj : Function.Injective P30 := by decide
  apply stage P30 V30 V31 Y30 Y31 (P30 (⟨8, by decide⟩ : Fin 9)) W30_0 Z30_0 A30_0 1 hc hinj
  · decide
  · decide
  · rw [counterOracle_real]
    congr 1
    funext r
    fin_cases r <;> norm_num [counterOracle, Y30, P30]
  · norm_num [dot, P30, Y30, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [W30_0]
  · norm_num [W30_0, Fin.sum_univ_succ]
  · funext r
    fin_cases r <;> norm_num [point, P30, W30_0, Y30, Fin.sum_univ_succ]
  · exact point_30_0
  · intro i hi
    have he := hinj hi
    subst i
    norm_num [W30_0]
  · intro i hi
    have hne : i ≠ (⟨8, by decide⟩ : Fin 9) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W30_0]
  · simpa only [show A30_0 = Finset.univ by decide] using correction_30_0


end
end SPLP.CounterTwo.K8

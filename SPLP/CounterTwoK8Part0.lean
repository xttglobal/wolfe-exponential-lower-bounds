/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalStageCertificate
import SPLP.ForcedWolfeSuffix

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def V0 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1]}
def Y0 : Fin 8 → ℚ := ![1, 1, 1, 1, 1, 1, 1, 1]

def P0 : Fin 2 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, -256]]
def A0_0 : Finset (Fin 2) := {⟨0, by decide⟩, ⟨1, by decide⟩}
def W0_0 : Fin 2 → ℚ := ![1, 0]
def Z0_0 : Fin 2 → ℚ := ![(43945 / 44204), (259 / 44204)]
def Q0_0 : Fin 8 → ℚ := ![(43427 / 44204), (42909 / 44204), (41873 / 44204), (39801 / 44204), (35657 / 44204), (27369 / 44204), (251 / 1028), (-87 / 172)]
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

def V1 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, -256]}
def Y1 : Fin 8 → ℚ := ![(43427 / 44204), (42909 / 44204), (41873 / 44204), (39801 / 44204), (35657 / 44204), (27369 / 44204), (251 / 1028), (-87 / 172)]

theorem correction_0_0 : Correction P0 A0_0 W0_0 A0_0 Z0_0 1 := by
  apply Correction.accept projection_0_0
  intro i hi
  fin_cases i <;> (try norm_num [A0_0] at hi) <;> norm_num [Z0_0]

theorem stage_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V0) (vector Y0)
      (realSet V1) (vector Y1) 1 ∧
    IsCorralAt (realSet V1) (vector Y1) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V0) (vector Y0) C y n →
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
    have hne : i ≠ (⟨1, by decide⟩ : Fin 2) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W0_0]
  · simpa only [show A0_0 = Finset.univ by decide] using correction_0_0

def P1 : Fin 3 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, -256], ![-2, -4, -8, -16, -32, -64, -128, 1]]
def A1_0 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
def W1_0 : Fin 3 → ℚ := ![(43945 / 44204), (259 / 44204), 0]
def Z1_0 : Fin 3 → ℚ := ![(254 / 257), (1 / 257), (2 / 257)]
def Q1_0 : Fin 8 → ℚ := ![(248 / 257), (242 / 257), (230 / 257), (206 / 257), (158 / 257), (62 / 257), (-130 / 257), 0]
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

def V2 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, -256], ![-2, -4, -8, -16, -32, -64, -128, 1]}
def Y2 : Fin 8 → ℚ := ![(248 / 257), (242 / 257), (230 / 257), (206 / 257), (158 / 257), (62 / 257), (-130 / 257), 0]

theorem correction_1_0 : Correction P1 A1_0 W1_0 A1_0 Z1_0 1 := by
  apply Correction.accept projection_1_0
  intro i hi
  fin_cases i <;> (try norm_num [A1_0] at hi) <;> norm_num [Z1_0]

theorem stage_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V1) (vector Y1)
      (realSet V2) (vector Y2) 1 ∧
    IsCorralAt (realSet V2) (vector Y2) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V1) (vector Y1) C y n →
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
    have hne : i ≠ (⟨2, by decide⟩ : Fin 3) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W1_0]
  · simpa only [show A1_0 = Finset.univ by decide] using correction_1_0

def P2 : Fin 4 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, -256], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, -256]]
def A2_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W2_0 : Fin 4 → ℚ := ![(254 / 257), (1 / 257), (2 / 257), 0]
def Z2_0 : Fin 4 → ℚ := ![(931 / 953), (-361508 / 31594809), (4701 / 244921), (1885 / 122937)]
def Q2_0 : Fin 8 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953), 0, 0]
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
def W2_1 : Fin 4 → ℚ := ![(1887515 / 1915421), 0, (20453 / 1915421), (1 / 257)]
def Z2_1 : Fin 4 → ℚ := ![(516076897 / 523980943), 0, (5502295 / 523980943), (2401751 / 523980943)]
def Q2_1 : Fin 8 → ℚ := ![(500268805 / 523980943), (484460713 / 523980943), (452844529 / 523980943), (389612161 / 523980943), (263147425 / 523980943), (10217953 / 523980943), (-185815112 / 523980943), (-93269064 / 523980943)]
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

def V3 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, -256]}
def Y3 : Fin 8 → ℚ := ![(500268805 / 523980943), (484460713 / 523980943), (452844529 / 523980943), (389612161 / 523980943), (263147425 / 523980943), (10217953 / 523980943), (-185815112 / 523980943), (-93269064 / 523980943)]

theorem correction_2_1 : Correction P2 A2_1 W2_1 A2_1 Z2_1 1 := by
  apply Correction.accept projection_2_1
  intro i hi
  fin_cases i <;> (try norm_num [A2_1] at hi) <;> norm_num [Z2_1]

theorem correction_2_0 : Correction P2 A2_0 W2_0 A2_1 Z2_1 2 := by
  refine Correction.delete (z := Z2_0) (θ := (122937 / 484445)) (a := ⟨1, by decide⟩) projection_2_0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [A2_0]
  · norm_num [Z2_0]
  · norm_num [Z2_0, W2_0]
  · norm_num
  · norm_num
  · norm_num [mix, W2_0, Z2_0]
  · intro i hi hne
    fin_cases i <;> (try norm_num [A2_0] at hi) <;>
      (try norm_num at hne) <;> norm_num [mix, W2_0, Z2_0]
  · have htail := (correction_2_1).warm_congr (mix W2_0 Z2_0 (122937 / 484445)) (by
      intro i hi
      fin_cases i <;> (try norm_num [A2_1] at hi) <;>
        norm_num [W2_1, mix, W2_0, Z2_0])
    simpa only [show A2_0 \ {⟨1, by decide⟩} = A2_1 by decide] using htail

theorem stage_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V2) (vector Y2)
      (realSet V3) (vector Y3) 2 ∧
    IsCorralAt (realSet V3) (vector Y3) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V2) (vector Y2) C y n →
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
    have hne : i ≠ (⟨3, by decide⟩ : Fin 4) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W2_0]
  · simpa only [show A2_0 = Finset.univ by decide] using correction_2_0

def P3 : Fin 4 → Fin 8 → ℚ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, -256], ![-2, -4, -8, -16, -32, -64, 1, 1]]
def A3_0 : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
def W3_0 : Fin 4 → ℚ := ![(516076897 / 523980943), (5502295 / 523980943), (2401751 / 523980943), 0]
def Z3_0 : Fin 4 → ℚ := ![(931 / 953), (1 / 129), (1 / 257), (361508 / 31594809)]
def Q3_0 : Fin 8 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953), 0, 0]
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

def V4 : Finset (Fin 8 → ℚ) := {![1, 1, 1, 1, 1, 1, 1, 1], ![-2, -4, -8, -16, -32, -64, -128, 1], ![-2, -4, -8, -16, -32, -64, 1, -256], ![-2, -4, -8, -16, -32, -64, 1, 1]}
def Y4 : Fin 8 → ℚ := ![(887 / 953), (843 / 953), (755 / 953), (579 / 953), (227 / 953), (-477 / 953), 0, 0]

theorem correction_3_0 : Correction P3 A3_0 W3_0 A3_0 Z3_0 1 := by
  apply Correction.accept projection_3_0
  intro i hi
  fin_cases i <;> (try norm_num [A3_0] at hi) <;> norm_num [Z3_0]

theorem stage_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V3) (vector Y3)
      (realSet V4) (vector Y4) 1 ∧
    IsCorralAt (realSet V4) (vector Y4) ∧
    ∀ C y n, WolfeMajorCycle (Counter.boxOracle 2 7) (realSet V3) (vector Y3) C y n →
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
    have hne : i ≠ (⟨3, by decide⟩ : Fin 4) := by
      intro he
      subst i
      exact hi rfl
    fin_cases i <;> (try norm_num at hne) <;> norm_num [W3_0]
  · simpa only [show A3_0 = Finset.univ by decide] using correction_3_0


end
end SPLP.CounterTwo.K8

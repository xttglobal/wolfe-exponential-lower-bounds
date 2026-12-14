/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK8Part7

namespace SPLP.CounterTwo.K8
noncomputable section
open SPLP.RationalCertificate

def suffix_31 (_hc : IsCorralAt (realSet V31) (vector Y31)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V31) (vector Y31) 0 :=
  .terminal (by
    have hy : vector Y31 = 0 := by
      ext r
      fin_cases r <;> norm_num [vector, Y31]
    rw [hy]
    simp)
def suffix_30 (hc : IsCorralAt (realSet V30) (vector Y30)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V30) (vector Y30) 1 :=
  let h := stage_30 hc
  .step 1 h.1 h.2.2 (suffix_31 h.2.1)
def suffix_29 (hc : IsCorralAt (realSet V29) (vector Y29)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V29) (vector Y29) 2 :=
  let h := stage_29 hc
  .step 2 h.1 h.2.2 (suffix_30 h.2.1)
def suffix_28 (hc : IsCorralAt (realSet V28) (vector Y28)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V28) (vector Y28) 3 :=
  let h := stage_28 hc
  .step 1 h.1 h.2.2 (suffix_29 h.2.1)
def suffix_27 (hc : IsCorralAt (realSet V27) (vector Y27)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V27) (vector Y27) 4 :=
  let h := stage_27 hc
  .step 2 h.1 h.2.2 (suffix_28 h.2.1)
def suffix_26 (hc : IsCorralAt (realSet V26) (vector Y26)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V26) (vector Y26) 5 :=
  let h := stage_26 hc
  .step 2 h.1 h.2.2 (suffix_27 h.2.1)
def suffix_25 (hc : IsCorralAt (realSet V25) (vector Y25)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V25) (vector Y25) 6 :=
  let h := stage_25 hc
  .step 2 h.1 h.2.2 (suffix_26 h.2.1)
def suffix_24 (hc : IsCorralAt (realSet V24) (vector Y24)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V24) (vector Y24) 7 :=
  let h := stage_24 hc
  .step 2 h.1 h.2.2 (suffix_25 h.2.1)
def suffix_23 (hc : IsCorralAt (realSet V23) (vector Y23)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V23) (vector Y23) 8 :=
  let h := stage_23 hc
  .step 2 h.1 h.2.2 (suffix_24 h.2.1)
def suffix_22 (hc : IsCorralAt (realSet V22) (vector Y22)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V22) (vector Y22) 9 :=
  let h := stage_22 hc
  .step 2 h.1 h.2.2 (suffix_23 h.2.1)
def suffix_21 (hc : IsCorralAt (realSet V21) (vector Y21)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V21) (vector Y21) 10 :=
  let h := stage_21 hc
  .step 2 h.1 h.2.2 (suffix_22 h.2.1)
def suffix_20 (hc : IsCorralAt (realSet V20) (vector Y20)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V20) (vector Y20) 11 :=
  let h := stage_20 hc
  .step 2 h.1 h.2.2 (suffix_21 h.2.1)
def suffix_19 (hc : IsCorralAt (realSet V19) (vector Y19)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V19) (vector Y19) 12 :=
  let h := stage_19 hc
  .step 2 h.1 h.2.2 (suffix_20 h.2.1)
def suffix_18 (hc : IsCorralAt (realSet V18) (vector Y18)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V18) (vector Y18) 13 :=
  let h := stage_18 hc
  .step 2 h.1 h.2.2 (suffix_19 h.2.1)
def suffix_17 (hc : IsCorralAt (realSet V17) (vector Y17)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V17) (vector Y17) 14 :=
  let h := stage_17 hc
  .step 2 h.1 h.2.2 (suffix_18 h.2.1)
def suffix_16 (hc : IsCorralAt (realSet V16) (vector Y16)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V16) (vector Y16) 15 :=
  let h := stage_16 hc
  .step 2 h.1 h.2.2 (suffix_17 h.2.1)
def suffix_15 (hc : IsCorralAt (realSet V15) (vector Y15)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V15) (vector Y15) 16 :=
  let h := stage_15 hc
  .step 2 h.1 h.2.2 (suffix_16 h.2.1)
def suffix_14 (hc : IsCorralAt (realSet V14) (vector Y14)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V14) (vector Y14) 17 :=
  let h := stage_14 hc
  .step 1 h.1 h.2.2 (suffix_15 h.2.1)
def suffix_13 (hc : IsCorralAt (realSet V13) (vector Y13)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V13) (vector Y13) 18 :=
  let h := stage_13 hc
  .step 2 h.1 h.2.2 (suffix_14 h.2.1)
def suffix_12 (hc : IsCorralAt (realSet V12) (vector Y12)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V12) (vector Y12) 19 :=
  let h := stage_12 hc
  .step 2 h.1 h.2.2 (suffix_13 h.2.1)
def suffix_11 (hc : IsCorralAt (realSet V11) (vector Y11)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V11) (vector Y11) 20 :=
  let h := stage_11 hc
  .step 2 h.1 h.2.2 (suffix_12 h.2.1)
def suffix_10 (hc : IsCorralAt (realSet V10) (vector Y10)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V10) (vector Y10) 21 :=
  let h := stage_10 hc
  .step 2 h.1 h.2.2 (suffix_11 h.2.1)
def suffix_9 (hc : IsCorralAt (realSet V9) (vector Y9)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V9) (vector Y9) 22 :=
  let h := stage_9 hc
  .step 2 h.1 h.2.2 (suffix_10 h.2.1)
def suffix_8 (hc : IsCorralAt (realSet V8) (vector Y8)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V8) (vector Y8) 23 :=
  let h := stage_8 hc
  .step 1 h.1 h.2.2 (suffix_9 h.2.1)
def suffix_7 (hc : IsCorralAt (realSet V7) (vector Y7)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V7) (vector Y7) 24 :=
  let h := stage_7 hc
  .step 1 h.1 h.2.2 (suffix_8 h.2.1)
def suffix_6 (hc : IsCorralAt (realSet V6) (vector Y6)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V6) (vector Y6) 25 :=
  let h := stage_6 hc
  .step 2 h.1 h.2.2 (suffix_7 h.2.1)
def suffix_5 (hc : IsCorralAt (realSet V5) (vector Y5)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V5) (vector Y5) 26 :=
  let h := stage_5 hc
  .step 2 h.1 h.2.2 (suffix_6 h.2.1)
def suffix_4 (hc : IsCorralAt (realSet V4) (vector Y4)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V4) (vector Y4) 27 :=
  let h := stage_4 hc
  .step 2 h.1 h.2.2 (suffix_5 h.2.1)
def suffix_3 (hc : IsCorralAt (realSet V3) (vector Y3)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V3) (vector Y3) 28 :=
  let h := stage_3 hc
  .step 1 h.1 h.2.2 (suffix_4 h.2.1)
def suffix_2 (hc : IsCorralAt (realSet V2) (vector Y2)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V2) (vector Y2) 29 :=
  let h := stage_2 hc
  .step 2 h.1 h.2.2 (suffix_3 h.2.1)
def suffix_1 (hc : IsCorralAt (realSet V1) (vector Y1)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V1) (vector Y1) 30 :=
  let h := stage_1 hc
  .step 1 h.1 h.2.2 (suffix_2 h.2.1)
def suffix_0 (hc : IsCorralAt (realSet V0) (vector Y0)) :
    ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V0) (vector Y0) 31 :=
  let h := stage_0 hc
  .step 1 h.1 h.2.2 (suffix_1 h.2.1)
def certificate : ForcedWolfeSuffix (Counter.boxOracle 2 7) (realSet V0) (vector Y0) 31 :=
  suffix_0 (by
    have h := initial_corral Y0
    simpa only [show V0 = {Y0} by decide] using h)
theorem exact_run :
    Nonempty (WolfeRun (Counter.boxOracle 2 7) (Counter.vertex (Counter.widths 2 7) ∅) 31) ∧
    ∀ M, WolfeRun (Counter.boxOracle 2 7) (Counter.vertex (Counter.widths 2 7) ∅) M → M = 31 := by
  have hC : realSet V0 = {vector Y0} := by
    rw [show V0 = {Y0} by decide]
    simp [realSet]
  have hy : vector Y0 = Counter.vertex (Counter.widths 2 7) ∅ := by
    ext r
    fin_cases r <;> norm_num [vector, Y0, Counter.vertex]
  have h : Nonempty (WolfeRun (Counter.boxOracle 2 7) (vector Y0) 31) ∧
      ∀ M, WolfeRun (Counter.boxOracle 2 7) (vector Y0) M → M = 31 :=
    ⟨⟨certificate.to_run hC⟩, fun _ run => certificate.length hC run⟩
  simpa only [hy] using h

end
end SPLP.CounterTwo.K8

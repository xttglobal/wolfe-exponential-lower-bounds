/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RatioStepTrace
import SPLP.CorrectionPathCongruence

namespace SPLP.ComputedCorrection
noncomputable section
variable {κ : Type} [DecidableEq κ]

structure Result (κ : Type) where
  support : Finset κ
  weights : κ → ℝ
  path : List (Finset κ)
  ratioTrace : List ℝ

/-- The finite correction program. Fuel is a support-cardinality bound;
each rejected projection consumes a supplied deletion request and shrinks
the support. The projection routine is instantiated by the certified solver. -/
def execute (project : Finset κ → κ → ℝ) :
    ℕ → List (Option κ) → Finset κ → (κ → ℝ) → Result κ
  | 0, _, A, w => ⟨A,w,[],[]⟩
  | fuel+1, picks, A, w =>
    let z := project A
    if ∀ i ∈ A, 0 < z i then ⟨A,z,[A],[]⟩ else
      let θ := RatioScan.step A w z
      let D := RatioScan.deletion A w z (picks.headD none)
      let next := execute project fuel picks.tail (A \ D) (mixWeights w z θ)
      ⟨next.support,next.weights,A::next.path,RatioScan.arithmeticTrace A w z++next.ratioTrace⟩

theorem next_sum (A : Finset κ) (w z : κ → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i)
    (hs : ∑ i ∈ A, w i=1) (hzs : ∑ i ∈ A, z i=1)
    (hbad : ∃ i ∈ A, z i ≤ 0) (pick : Option κ) :
    ∑ i ∈ A \ RatioScan.deletion A w z pick, mixWeights w z (RatioScan.step A w z) i=1 := by
  rw [(RatioScan.deletion_spec A w z hw hbad pick).sum_sdiff,mixWeights_sum,hs,hzs]
  ring

variable {ι : Type} [Fintype ι]

/-- No timeout branch is reached with the prescribed support-cardinality
fuel. Every output is a genuine correction path, with its full minor count. -/
theorem execute_spec (p : κ → EuclideanSpace ℝ ι) (project : Finset κ → κ → ℝ)
    (hproj : ∀ A, A.Nonempty → AffineProjectionOn p A (project A))
    (fuel : ℕ) (picks : List (Option κ)) (A : Finset κ) (w : κ → ℝ)
    (hfuel : A.card ≤ fuel) (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∑ i ∈ A, w i=1) :
    CorrectionPath (AffineProjectionOn p) A w (execute project fuel picks A w).support
      (execute project fuel picks A w).weights (execute project fuel picks A w).path := by
  induction fuel generalizing picks A w with
  | zero =>
    have he : A=∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at hs
  | succ fuel ih =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hs];norm_num)
    have hz := hproj A hA
    by_cases hpos : ∀ i ∈ A, 0 < project A i
    · simpa only [execute,if_pos hpos] using CorrectionPath.accept hz hpos
    · have hbad : ∃ i ∈ A, project A i ≤ 0 := by push Not at hpos;exact hpos
      have hθ := RatioScan.step_spec A w (project A) hw
      have hD := RatioScan.deletion_spec A w (project A) hw hbad (picks.headD none)
      have hnext := ih picks.tail (A \ RatioScan.deletion A w (project A) (picks.headD none))
        (mixWeights w (project A) (RatioScan.step A w (project A)))
        (by have hh:=hD.card_drop;omega)
        (fun i hi => hθ.2.2.1 i (Finset.sdiff_subset hi))
        (next_sum A w (project A) hw hs hz.1 hbad _)
      simpa only [execute,if_neg hpos] using CorrectionPath.delete hz hbad hθ hD hnext

end
end SPLP.ComputedCorrection

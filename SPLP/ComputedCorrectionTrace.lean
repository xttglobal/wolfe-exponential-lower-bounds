/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ComputedCorrection
import SPLP.MinorStage

namespace SPLP.ComputedCorrection
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

/-- Every arithmetic result in the program's complete ratio trace belongs
to a genuine visited stage of its own correction execution. -/
theorem trace_visited_stage (p : κ → EuclideanSpace ℝ ι)
    (project : Finset κ → κ → ℝ)
    (hproj : ∀ A, A.Nonempty → AffineProjectionOn p A (project A))
    (fuel : ℕ) (picks : List (Option κ)) (A : Finset κ) (w : κ → ℝ)
    (hfuel : A.card ≤ fuel) (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∑ i ∈ A, w i=1)
    {x : ℝ} (hx : x ∈ (execute project fuel picks A w).ratioTrace) :
    ∃ C v, MinorStage p A w (execute project fuel picks A w).support
      (execute project fuel picks A w).weights (execute project fuel picks A w).path.length C v ∧
      x ∈ RatioScan.arithmeticTrace C v (project C) := by
  induction fuel generalizing picks A w with
  | zero => simp [execute] at hx
  | succ fuel ih =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hs];norm_num)
    have hz := hproj A hA
    by_cases hpos : ∀ i ∈ A, 0 < project A i
    · simp only [execute,if_pos hpos,List.not_mem_nil] at hx
    · have hbad : ∃ i ∈ A, project A i ≤ 0 := by push Not at hpos;exact hpos
      have hθ := RatioScan.step_spec A w (project A) hw
      have hD := RatioScan.deletion_spec A w (project A) hw hbad (picks.headD none)
      have hf : (A \ RatioScan.deletion A w (project A) (picks.headD none)).card ≤ fuel := by
        have hh:=hD.card_drop;omega
      have hn := next_sum A w (project A) hw hs hz.1 hbad (picks.headD none)
      have hnonneg : ∀ i ∈ A \ RatioScan.deletion A w (project A) (picks.headD none),
          0 ≤ mixWeights w (project A) (RatioScan.step A w (project A)) i :=
        fun i hi => hθ.2.2.1 i (Finset.sdiff_subset hi)
      have hnext := execute_spec p project hproj fuel picks.tail
        (A \ RatioScan.deletion A w (project A) (picks.headD none))
        (mixWeights w (project A) (RatioScan.step A w (project A))) hf hnonneg hn
      simp only [execute,if_neg hpos,List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨A,w,.first ((execute_spec p project hproj (fuel+1) picks A w hfuel hw hs).to_minor),hx⟩
      · obtain ⟨C,v,hvisit,hx⟩ := ih picks.tail _ _ hf hnonneg hn hx
        refine ⟨C,v,?_,hx⟩
        simpa only [execute,if_neg hpos,List.length_cons] using
          MinorStage.after hz hbad hθ hD hnext.to_minor hvisit

omit [Fintype ι] in
def ratioOperations (path : List (Finset κ)) : ℕ :=
  (path.map fun A => 6*A.card+1).sum

omit [Fintype ι] in
theorem trace_operations (project : Finset κ → κ → ℝ)
    (fuel : ℕ) (picks : List (Option κ)) (A : Finset κ) (w : κ → ℝ) :
    (execute project fuel picks A w).ratioTrace.length ≤
      ratioOperations (execute project fuel picks A w).path := by
  induction fuel generalizing picks A w with
  | zero => simp [execute,ratioOperations]
  | succ fuel ih =>
    by_cases hpos : ∀ i ∈ A, 0 < project A i
    · simp only [execute,if_pos hpos];exact Nat.zero_le _
    · have hh := RatioScan.arithmeticTrace_length_le A w (project A)
      have hn := ih picks.tail (A \ RatioScan.deletion A w (project A) (picks.headD none))
        (mixWeights w (project A) (RatioScan.step A w (project A)))
      simp only [execute,if_neg hpos,List.length_append,ratioOperations,List.map_cons,List.sum_cons]
      exact Nat.add_le_add hh hn

end
end SPLP.ComputedCorrection

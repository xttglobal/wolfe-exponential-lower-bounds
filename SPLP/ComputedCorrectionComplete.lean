/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ComputedCorrection
import SPLP.AffineProjectionExistence

namespace SPLP.ComputedCorrection
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

/-- Every semantic correction path is reproduced by the program for some
sequence of its permitted deletion requests. Inactive coefficients are free;
the complete support path and every active output coefficient are identical. -/
theorem execute_reproduces (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p)
    (project : Finset κ → κ → ℝ)
    (hproj : ∀ A, A.Nonempty → AffineProjectionOn p A (project A))
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (hpath : CorrectionPath (AffineProjectionOn p) A w B u path)
    (fuel : ℕ) (hfuel : path.length ≤ fuel)
    (v : κ → ℝ) (hv : ∀ i ∈ A, v i=w i) (hv0 : ∀ i ∈ A, 0 ≤ v i) :
    ∃ picks, (execute project fuel picks A v).support=B ∧
      (execute project fuel picks A v).path=path ∧
      ∀ i ∈ B, (execute project fuel picks A v).weights i=u i := by
  induction hpath generalizing fuel v with
  | @accept A w z hz hpos =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1];norm_num)
    have he := affineProjectionOn_coefficients_unique p hp (hproj A hA) hz
    have hpos' : ∀ i ∈ A, 0 < project A i := fun i hi => by rw [he i hi];exact hpos i hi
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      exact ⟨[],by simp only [execute,if_pos hpos'],by simp only [execute,if_pos hpos'],
        by simpa only [execute,if_pos hpos'] using he⟩
  | @delete A w z θ D B u path hz hbad hθ hD hnext ih =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1];norm_num)
    have he := affineProjectionOn_coefficients_unique p hp (hproj A hA) hz
    have hpos' : ¬ ∀ i ∈ A, 0 < project A i := by
      intro h
      obtain ⟨i,hi,hzi⟩ := hbad
      have hh := h i hi
      rw [he i hi] at hh
      linarith
    have hθ' := hθ.congr hv he
    have hstep := RatioScan.step_eq A v (project A) hv0 hθ'
    have hmix : ∀ i ∈ A,
        mixWeights v (project A) (RatioScan.step A v (project A)) i=mixWeights w z θ i := by
      intro i hi
      simp only [mixWeights,hstep,hv i hi,he i hi]
    obtain ⟨pick,hpick⟩ := RatioScan.deletion_complete A v (project A) D (hD.congr hmix)
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      obtain ⟨picks,hs,hpath,hw⟩ := ih fuel (by simpa using hfuel)
        (mixWeights v (project A) (RatioScan.step A v (project A)))
        (fun i hi => hmix i (Finset.sdiff_subset hi))
        (fun i hi => (RatioScan.step_spec A v (project A) hv0).2.2.1 i (Finset.sdiff_subset hi))
      refine ⟨pick::picks,?_,?_,?_⟩
      · simpa only [execute,if_neg hpos',List.headD_cons,List.tail_cons,hpick] using hs
      · simp only [execute,if_neg hpos',List.headD_cons,List.tail_cons,hpick,hpath]
      · simpa only [execute,if_neg hpos',List.headD_cons,List.tail_cons,hpick] using hw

end
end SPLP.ComputedCorrection

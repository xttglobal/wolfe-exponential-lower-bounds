/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSExecution
import SPLP.SimplexReplayStart

namespace SPLP.Simplex
noncomputable section

/-- The full printed weighted lifted NNLS input, with no support restriction. -/
def nnlsColumns (k : ℕ) : Coord k → EuclideanSpace ℝ (Option (Coord k)) :=
  Diagonal.columns (nnlsWeight k) (Lift.column ∘ vertices k)

theorem nnls_zero_gradient (k : ℕ) (i : Coord k) :
    nnlsGradient (nnlsColumns k) Lift.target ∅ 0 i= -nnlsWeight k i := by
  simp only [nnlsGradient,weightedPoint,Finset.sum_empty,zero_sub,inner_neg_right,
    nnlsColumns,Diagonal.columns,Function.comp_apply,real_inner_smul_left]
  rw [Lift.column,Lift.target,Lift.attach_inner]
  simp

theorem nnls_zero_unique_entering (k : ℕ) :
    nnlsGradient (nnlsColumns k) Lift.target ∅ 0 none<0 ∧
    ∀ i : Coord k,i≠none → nnlsGradient (nnlsColumns k) Lift.target ∅ 0 none<
      nnlsGradient (nnlsColumns k) Lift.target ∅ 0 i := by
  simp only [nnls_zero_gradient,nnlsWeight_base]
  exact ⟨by norm_num,fun i hi => neg_lt_neg (nnlsWeight_nonbase_lt_one k i hi)⟩

def nnlsBaseWeights (k : ℕ) : Coord k → ℝ :=
  Diagonal.weights (nnlsWeight k) (Projective.weights (Lift.scale (base k)) (replayInitialWeights k))

theorem nnls_base_projection (k : ℕ) :
    LeastSquaresProjectionOn (nnlsColumns k) Lift.target {none} (nnlsBaseWeights k) := by
  have h := Lift.projection_lifts_on (vertices k) (replayInitialWeights_projection k)
  rw [replayInitialWeights_point] at h
  exact Diagonal.projection_scaled (nnlsWeight_pos k) h

theorem nnls_base_projection_coefficient (k : ℕ) (W : Coord k → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns k) Lift.target {none} W) :
    W none=Lift.scale (base k) := by
  have h := Lift.weighted_projection_coefficients_on (vertices k)
    (vertices_linearIndependent k).affineIndependent {none} (replayInitialWeights k)
    (replayInitialWeights_projection k) (nnlsWeight k) (nnlsWeight_pos k) W hW none (by simp)
  simpa only [replayInitialWeights_point,replayInitialWeights,if_true,nnlsWeight_base,mul_one,div_one] using h

theorem nnls_base_correction_unique (k : ℕ) {B : Finset (Coord k)} {w W : Coord k → ℝ}
    {path : List (Finset (Coord k))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) {none} w B W path) :
    B={none} ∧ path=[{none}] ∧ W none=Lift.scale (base k) := by
  cases run with
  | accept hW _ => exact ⟨rfl,rfl,nnls_base_projection_coefficient k W hW⟩
  | delete hZ hbad _ _ _ =>
    obtain ⟨i,hi,hzi⟩ := hbad
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    rw [nnls_base_projection_coefficient k _ hZ] at hzi
    exact ((not_lt_of_ge hzi) (Lift.scale_pos _)).elim

/-- An explicit actual first NNLS update from zero. -/
theorem nnls_initial_step_exists (k : ℕ) :
    NNLSMajorStep (nnlsColumns k) Lift.target ∅ 0 {none} (nnlsBaseWeights k) [{none}] := by
  refine ⟨none,by simp,(nnls_zero_unique_entering k).1,?_,?_⟩
  · intro i
    by_cases hi : i=none
    · subst i;exact le_rfl
    · exact ((nnls_zero_unique_entering k).2 i hi).le
  · apply CorrectionPath.accept (nnls_base_projection k)
    intro i hi
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    rw [nnls_base_projection_coefficient k _ (nnls_base_projection k)]
    exact Lift.scale_pos _

/-- Every actual first major update selects the base and accepts its first
projection. The result is quantified over the algorithm relation, not over
runs stipulated to follow the desired recursive schedule. -/
theorem nnls_initial_step_unique (k : ℕ) {B : Finset (Coord k)} {W : Coord k → ℝ}
    {path : List (Finset (Coord k))}
    (run : NNLSMajorStep (nnlsColumns k) Lift.target ∅ 0 B W path) :
    B={none} ∧ path=[{none}] ∧ W none=Lift.scale (base k) ∧
      weightedPoint (nnlsColumns k) B W=Lift.spanPoint (base k) := by
  obtain ⟨i,_,_,hmin,hcorr⟩ := run
  have hi : i=none := by
    by_contra hn
    exact (not_lt_of_ge (hmin none)) ((nnls_zero_unique_entering k).2 i hn)
  subst i
  simp only [Finset.insert_empty] at hcorr
  obtain ⟨hB,hpath,hW⟩ := nnls_base_correction_unique k hcorr
  refine ⟨hB,hpath,hW,?_⟩
  have hp := hcorr.output_projection
  rw [hB] at hp ⊢
  have h := Lift.weighted_projection_point_on (vertices k) {none} (replayInitialWeights k)
    (replayInitialWeights_projection k) (nnlsWeight k) (nnlsWeight_pos k) W hp
  rwa [replayInitialWeights_point] at h

end
end SPLP.Simplex

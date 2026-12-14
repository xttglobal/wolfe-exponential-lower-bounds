/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorMajor

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
theorem oracle_at_unique_gradient {p : κ → E} {b : E} {R : ℝ} (hR : 0 < R)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {A : Finset κ} {w : κ → ℝ} (hw : LeastSquaresProjectionOn p b A w)
    (i : κ) (hneg : nnlsGradient p b A w i < 0)
    (hunique : ∀ j, j ≠ i → nnlsGradient p b A w i < nnlsGradient p b A w j) :
    oracle (weightedPoint p A w-b) = vertices p b R (some i) := by
  obtain ⟨j,hj⟩ := (horacle (weightedPoint p A w-b)).1
  have hmin := (horacle (weightedPoint p A w-b)).2 (some i)
  rw [← hj] at hmin
  have hpi := vertex_price hw R i
  cases j with
  | none =>
    have ha := anchor_price hw
    change inner ℝ (-b) _ ≤ _ at hmin
    have hn := mul_neg_of_pos_of_neg hR hneg
    exact False.elim (by linarith)
  | some j =>
    have he : j=i := by
      by_contra hji
      have hpj := vertex_price hw R j
      have hh := mul_lt_mul_of_pos_left (hunique j hji) hR
      linarith
    subst j
    exact hj.symm

omit [Fintype κ] in
/-- Every time of an NNLS run, including its zero start, is an actual
least-squares projection with positive active coefficients. -/
theorem nnls_completed {p : κ → E} {b : E} {N : ℕ} (run : NNLSRun p b N)
    (m : ℕ) (hm : m ≤ N) : LeastSquaresProjectionOn p b (run.support m) (run.weights m) ∧
      ∀ i ∈ run.support m, 0 < run.weights m i := by
  by_cases hz : m=0
  · subst m
    rw [run.initial_support,run.initial_weights]
    exact ⟨empty_projection p b 0,by simp⟩
  · exact run.completed_projection (by omega) hm

/-- Assemble the actual major cycles into an existing WolfeRun, preserving
every completed point, maintained support and minor-projection count. -/
theorem run_forward {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {N : ℕ} (run : NNLSRun p b N)
    (hunique : ∀ m < N, ∃ i, nnlsGradient p b (run.support m) (run.weights m) i < 0 ∧
      ∀ j, j ≠ i → nnlsGradient p b (run.support m) (run.weights m) i <
        nnlsGradient p b (run.support m) (run.weights m) j) :
    ∃ wolfe : WolfeRun oracle (-b) N,
      (∀ m, wolfe.point m = weightedPoint p (run.support m) (run.weights m)-b) ∧
      (∀ m, wolfe.corral m = maintainedSet (vertices p b R) (support (run.support m))) ∧
      (∀ m, wolfe.minorCount m = (run.minorPath m).length) := by
  have hRp : 0 < R := by rw [hR]; positivity
  let wolfe : WolfeRun oracle (-b) N := {
    point := fun m => weightedPoint p (run.support m) (run.weights m)-b
    corral := fun m => maintainedSet (vertices p b R) (support (run.support m))
    minorCount := fun m => (run.minorPath m).length
    initial := by simp [run.initial_support,weightedPoint]
    initial_corral := by simp [run.initial_support,support,maintainedSet,vertices]
    step := by
      intro m hm
      obtain ⟨i,hneg,hu⟩ := hunique m hm
      obtain ⟨j,hj,_,hjmin,hcorr⟩ := run.step m hm
      have he : j=i := by
        by_contra hji
        exact not_lt_of_ge (hjmin i) (hu j hji)
      subst j
      obtain ⟨hw,hpos⟩ := nnls_completed run m hm.le
      exact major_forward hp hL hR hproj hw hpos i hj hneg hjmin hcorr
        (oracle_at_unique_gradient hRp horacle hw i hneg hu)
    terminal := by
      obtain ⟨i,hi⟩ := (horacle (weightedPoint p (run.support N) (run.weights N)-b)).1
      rw [← hi]
      exact (stopping_iff (nnls_completed run N le_rfl).1 hRp).mpr run.terminal i }
  exact ⟨wolfe,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end
end SPLP.Anchor

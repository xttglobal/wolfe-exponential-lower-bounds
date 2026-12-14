/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexSupportPrices

namespace SPLP
noncomputable section

theorem nnlsSlice_mem {α : Type} (f : ℕ → α) (s n t : ℕ) (hlo : s ≤ t) (hhi : t<s+n) :
    f t∈nnlsSlice f s n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : t=s
    · subst t
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      exact ih (s+1) (by omega) (by omega)

namespace Simplex

theorem nnls_run_completed_support_mem (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N)
    (m : ℕ) (hm : 0<m) (hN : m ≤ N) : run.support m∈nnlsSupportList k := by
  rw [← nnls_run_supports_exact k run]
  exact nnlsSlice_mem run.support 1 N m (by omega) (by omega)

/-- Every major step of every actual complete run has one strictly smallest
negative gradient among the entire input. This includes the zero start. -/
theorem nnls_run_unique_entering (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N)
    (m : ℕ) (hm : m<N) :
    ∃ i : Coord k,nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<0 ∧
      ∀ j,j≠i → nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<
        nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) j := by
  by_cases hzero : m=0
  · subst m
    rw [run.initial_support,run.initial_weights]
    exact ⟨none,nnls_zero_unique_entering k⟩
  · obtain ⟨a,ha,_,hd⟩ := nnlsSupportList_price_certificate k (run.support m)
      (nnls_run_completed_support_mem k run m (by omega) hm.le)
    have hW := (run.completed_projection (by omega : 0<m) hm.le).1
    have hpoint := Lift.weighted_projection_point_on (vertices k) _ a ha
      (nnlsWeight k) (nnlsWeight_pos k) (run.weights m) hW
    change weightedPoint (nnlsColumns k) (run.support m) (run.weights m)=
      Lift.spanPoint (weightedPoint (vertices k) (run.support m) a) at hpoint
    have hg (i : Coord k) : nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i=
        nnlsPrice k (weightedPoint (vertices k) (run.support m) a) i := by
      unfold nnlsGradient
      rw [hpoint]
      rfl
    rcases hd with hstop | hunique
    · obtain ⟨i,_,hneg,_,_⟩ := run.step m hm
      rw [hg] at hneg
      exact (not_lt_of_ge (hstop i) hneg).elim
    · simpa only [hg] using hunique

/-- The existing algorithm relation must select that unique label: it is
not merely the existence of an unrelated uniquely negative price. -/
theorem nnls_run_entering_forced (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N)
    (m : ℕ) (hm : m<N) :
    ∃ i : Coord k,i∉run.support m ∧
      nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<0 ∧
      (∀ j,j≠i → nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<
        nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) j) ∧
      CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target)
        (insert i (run.support m)) (Function.update (run.weights m) i 0)
        (run.support (m+1)) (run.weights (m+1)) (run.minorPath m) := by
  obtain ⟨i,hneg,hunique⟩ := nnls_run_unique_entering k run m hm
  obtain ⟨j,hj,_,hmin,hcorr⟩ := run.step m hm
  have he : j=i := by
    by_contra h
    exact not_lt_of_ge (hmin i) (hunique j h)
  subst j
  exact ⟨i,hj,hneg,hunique,hcorr⟩

/-- Every clause of the printed exact NNLS path proposition on the literal
input: the recursive support list, exact major count, and unique entering
choices, with existence established separately for every level. -/
theorem exact_nnls_path (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    nnlsSlice run.support 1 N=nnlsSupportList k ∧ N=4*2^k-3 ∧
    ∀ m<N,∃ i : Coord k,i∉run.support m ∧
      nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<0 ∧
      (∀ j,j≠i → nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) i<
        nnlsGradient (nnlsColumns k) Lift.target (run.support m) (run.weights m) j) ∧
      CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target)
        (insert i (run.support m)) (Function.update (run.weights m) i 0)
        (run.support (m+1)) (run.weights (m+1)) (run.minorPath m) :=
  ⟨nnls_run_supports_exact k run,nnls_run_major_count k run,nnls_run_entering_forced k run⟩

end Simplex
end
end SPLP

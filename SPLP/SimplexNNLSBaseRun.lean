/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexNNLSInitialization

namespace SPLP.Simplex
noncomputable section

theorem nnls_run_length_pos (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) : 0<N := by
  by_contra hn
  have hN : N=0 := by omega
  subst N
  have ht := run.terminal none
  rw [run.initial_support,run.initial_weights] at ht
  exact (not_lt_of_ge ht) (nnls_zero_unique_entering k).1

theorem nnls_run_first_update (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    run.support 1={none} ∧ run.minorPath 0=[{none}] ∧ run.weights 1 none=Lift.scale (base k) ∧
      weightedPoint (nnlsColumns k) (run.support 1) (run.weights 1)=Lift.spanPoint (base k) := by
  have h := run.step 0 (nnls_run_length_pos k run)
  rw [run.initial_support,run.initial_weights] at h
  exact nnls_initial_step_unique k h

theorem coord_zero_eq_none (i : Coord 0) : i=none := by
  rcases i with _ | ⟨j,t⟩
  · rfl
  · exact Fin.elim0 j

theorem nnls_base_terminal (k : ℕ) :
    nnlsGradient (nnlsColumns k) Lift.target {none} (nnlsBaseWeights k) none=0 := by
  have hp := (nnls_initial_step_unique k (nnls_initial_step_exists k)).2.2.2
  unfold nnlsGradient
  rw [hp]
  change nnlsPrice k (base k) none=0
  rw [nnlsPrice_eq,vertices_none,real_inner_self_eq_norm_sq,sub_self,mul_zero]

/-- The actual level-zero NNLS execution, with its stopping test checked. -/
def nnlsBaseRun : NNLSRun (nnlsColumns 0) Lift.target 1 where
  support m := if m=0 then ∅ else {none}
  weights m := if m=0 then 0 else nnlsBaseWeights 0
  minorPath _ := [{none}]
  initial_support := by simp
  initial_weights := by simp
  step m hm := by
    have he : m=0 := by omega
    subst m
    simpa using nnls_initial_step_exists 0
  terminal i := by
    rw [coord_zero_eq_none i]
    simp only [one_ne_zero,if_false]
    exact (nnls_base_terminal 0).ge

/-- The base case of the recursive path theorem is forced for every legal
execution, including all minor-projection and zero-deletion choices. -/
theorem nnls_base_run_exact {N : ℕ} (run : NNLSRun (nnlsColumns 0) Lift.target N) :
    N=1 ∧ run.support 1={none} ∧ run.minorPath 0=[{none}] ∧
      weightedPoint (nnlsColumns 0) (run.support 1) (run.weights 1)=Lift.spanPoint (base 0) := by
  have hpos := nnls_run_length_pos 0 run
  have hfirst := nnls_run_first_update 0 run
  have hn : N=1 := by
    by_contra hN
    have hlarge : 1<N := by omega
    obtain ⟨i,hi,_,_,_⟩ := run.step 1 hlarge
    rw [hfirst.1,coord_zero_eq_none i] at hi
    exact hi (by simp)
  exact ⟨hn,hfirst.1,hfirst.2.1,hfirst.2.2.2⟩

end
end SPLP.Simplex

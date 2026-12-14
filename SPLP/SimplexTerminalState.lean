/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexSeparation

namespace SPLP.Simplex
noncomputable section

/-- A positive normalized state passing the literal NNLS stopping test is
the certified reference optimum, with exactly the printed terminal support
and barycentric weights. No recursive execution assertion is assumed. -/
theorem terminal_reference_state (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (hp : ∀ i∈A,0<a i)
    (stop : ∀ i,0 ≤ nnlsPrice k (weightedPoint (vertices k) A a) i) :
    weightedPoint (vertices k) A a=optimum k ∧ A=terminalIndices k ∧
      ∀ i∈A,a i=terminalWeight k i := by
  let w : Coord k → ℝ := fun i => if i∈A then a i else 0
  have hw : ∀ i,0 ≤ w i := by
    intro i
    dsimp [w]
    split_ifs with hi
    · exact (hp i hi).le
    · exact le_rfl
  have hsum : ∑ i,w i=1 := by simpa [w] using hs
  have hpoint : (∑ i,w i • vertices k i)=weightedPoint (vertices k) A a := by
    simp [w,weightedPoint,ite_smul]
  have hconv : weightedPoint (vertices k) A a∈convexHull ℝ (Set.range (vertices k)) :=
    mem_convexHull_of_exists_fintype w (vertices k) hw hsum
      (fun i => Set.mem_range_self i) hpoint
  have hcert : ∀ v∈Set.range (vertices k),‖weightedPoint (vertices k) A a‖^2 ≤
      inner ℝ v (weightedPoint (vertices k) A a) := by
    rintro v ⟨i,rfl⟩
    have h := stop i
    rw [nnlsPrice_eq] at h
    have hf : 0<nnlsWeight k i/(1+‖weightedPoint (vertices k) A a‖^2) :=
      div_pos (nnlsWeight_pos k i) (by positivity)
    nlinarith
  have hn : ‖weightedPoint (vertices k) A a‖ ≤ ‖optimum k‖ := by
    have h := norm_sq_add_distance_le (history_inner_ge hcert (optimum k) (optimum_mem_convexHull k))
    nlinarith [sq_nonneg ‖optimum k-weightedPoint (vertices k) A a‖,
      norm_nonneg (weightedPoint (vertices k) A a),norm_nonneg (optimum k)]
  have he := (optimum_minimum k).2 _ hconv hn
  have hweights : w=terminalWeight k := terminalWeight_unique k hsum (hpoint.trans he)
  refine ⟨he,?_,?_⟩
  · ext i
    constructor
    · intro hi
      apply (terminalWeight_pos_iff k i).mp
      rw [← hweights]
      simpa only [w,if_pos hi] using hp i hi
    · intro hi
      by_contra hn
      have h := (terminalWeight_pos_iff k i).mpr hi
      rw [← hweights] at h
      simp only [w,if_neg hn,lt_self_iff_false] at h
  · intro i hi
    have h := congrFun hweights i
    simpa only [w,if_pos hi] using h

def terminalNNLSWeights (k : ℕ) : Coord k → ℝ :=
  Diagonal.weights (nnlsWeight k) (Projective.weights (Lift.scale (optimum k)) (terminalWeight k))

theorem nnls_terminal_nonempty (k : ℕ) (A : Finset (Coord k)) (W : Coord k → ℝ)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target A W i) : A.Nonempty := by
  by_contra h
  have hA : A=∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hh := stop none
  rw [hA] at hh
  have he : nnlsGradient (nnlsColumns k) Lift.target ∅ W none=
      nnlsGradient (nnlsColumns k) Lift.target ∅ 0 none := by
    simp only [nnlsGradient,weightedPoint,Finset.sum_empty]
  rw [he,nnls_zero_gradient,nnlsWeight_base] at hh
  norm_num at hh

/-- Classification of every actual positive least-squares state satisfying
the stopping test on the full printed input. It determines support,
physical point, and all active coefficients. -/
theorem terminal_nnls_state (k : ℕ) (A : Finset (Coord k)) (W : Coord k → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns k) Lift.target A W)
    (hp : ∀ i∈A,0<W i) (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target A W i) :
    A=terminalIndices k ∧ weightedPoint (nnlsColumns k) A W=Lift.spanPoint (optimum k) ∧
      ∀ i∈A,W i=terminalNNLSWeights k i := by
  let u : Coord k → ℝ := fun i => nnlsWeight k i*W i
  have he : Diagonal.weights (nnlsWeight k) u=W := by
    funext i
    exact mul_div_cancel_left₀ (W i) (nnlsWeight_pos k i).ne'
  have hu : LeastSquaresProjectionOn (Lift.column ∘ vertices k) Lift.target A u := by
    apply (Diagonal.projection_iff (nnlsWeight_pos k)).mp
    rwa [he]
  obtain ⟨hpos,ha⟩ := Lift.projection_normalizes_on (vertices k) (nnls_terminal_nonempty k A W stop) hu
  let a : Coord k → ℝ := fun i => u i/(∑ j∈A,u j)
  have hapos : ∀ i∈A,0<a i := fun i hi => div_pos (mul_pos (nnlsWeight_pos k i) (hp i hi)) hpos
  have hpoint := Lift.weighted_projection_point_on (vertices k) A a ha
    (nnlsWeight k) (nnlsWeight_pos k) W hW
  change weightedPoint (nnlsColumns k) A W=Lift.spanPoint (weightedPoint (vertices k) A a) at hpoint
  have ht : ∀ i,0 ≤ nnlsPrice k (weightedPoint (vertices k) A a) i := by
    intro i
    have h := stop i
    unfold nnlsGradient at h
    rw [hpoint] at h
    exact h
  obtain ⟨hopt,hA,hcoef⟩ := terminal_reference_state k A a ha.1 hapos ht
  refine ⟨hA,by simpa only [hopt] using hpoint,?_⟩
  intro i hi
  have h := Lift.weighted_projection_coefficients_on (vertices k)
    (vertices_linearIndependent k).affineIndependent A a ha (nnlsWeight k) (nnlsWeight_pos k) W hW i hi
  rw [hopt,hcoef i hi] at h
  exact h

/-- Every complete actual run reaches O_k and its certified optimum,
independently of the still separate recursive path/count theorem. -/
theorem nnls_run_terminal_state (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    run.support N=terminalIndices k ∧
      weightedPoint (nnlsColumns k) (run.support N) (run.weights N)=Lift.spanPoint (optimum k) ∧
      ∀ i∈run.support N,run.weights N i=terminalNNLSWeights k i := by
  have h := run.completed_projection (nnls_run_length_pos k run) le_rfl
  exact terminal_nnls_state k _ _ h.1 h.2 run.terminal

end
end SPLP.Simplex

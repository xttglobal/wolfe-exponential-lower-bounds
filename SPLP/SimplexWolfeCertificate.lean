/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWolfePrefix

namespace SPLP.Simplex
noncomputable section

/-- The printed NNLS optimum coefficients, in closed form. -/
theorem terminalNNLSWeights_formula (k : ℕ) (i : Coord k) :
    terminalNNLSWeights k i = terminalWeight k i / ((1+a k)*nnlsWeight k i) := by
  simp only [terminalNNLSWeights,Diagonal.weights,Projective.weights,Lift.scale,optimum_norm_sq]
  field_simp

theorem terminalNNLSWeights_nonneg (k : ℕ) (i : Coord k) : 0 ≤ terminalNNLSWeights k i := by
  rw [terminalNNLSWeights_formula]
  exact div_nonneg (terminalWeight_nonneg k i) (mul_pos (by linarith [a_pos k]) (nnlsWeight_pos k i)).le

theorem terminalNNLSWeights_zero_off (k : ℕ) (i : Coord k) (hi : i ∉ terminalIndices k) :
    terminalNNLSWeights k i = 0 := by
  rw [terminalNNLSWeights_formula,terminalWeight_zero_off k i hi,zero_div]

theorem terminalNNLSWeights_projection (k : ℕ) :
    LeastSquaresProjectionOn (nnlsColumns k) Lift.target (terminalIndices k) (terminalNNLSWeights k) := by
  have h := Lift.projection_lifts_on (vertices k) (terminalWeight_projection k)
  rw [terminalWeight_support_point] at h
  exact Diagonal.projection_scaled (nnlsWeight_pos k) h

theorem terminalNNLSWeights_point (k : ℕ) :
    weightedPoint (nnlsColumns k) (terminalIndices k) (terminalNNLSWeights k) = Lift.spanPoint (optimum k) := by
  have h := Lift.weighted_projection_point_on (vertices k) (terminalIndices k) (terminalWeight k)
    (terminalWeight_projection k) (nnlsWeight k) (nnlsWeight_pos k) (terminalNNLSWeights k)
    (terminalNNLSWeights_projection k)
  rwa [terminalWeight_support_point] at h

theorem terminalNNLSWeights_full_sum (k : ℕ) :
    ∑ i, terminalNNLSWeights k i = ∑ i ∈ terminalIndices k, terminalNNLSWeights k i := by
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => terminalNNLSWeights_zero_off k i hi)

theorem terminalNNLSWeights_full_point (k : ℕ) :
    weightedPoint (nnlsColumns k) Finset.univ (terminalNNLSWeights k) = Lift.spanPoint (optimum k) := by
  rw [← terminalNNLSWeights_point]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [terminalNNLSWeights_zero_off k i hi,zero_smul]

/-- Nonnegative barycentric coefficients of the printed anchored optimum,
defined directly from the closed-form reference coefficients, not a run. -/
def wolfeOptimumWeights (k : ℕ) : Option (Coord k) → ℝ :=
  Anchor.weights (anchorRadius k) Finset.univ (terminalNNLSWeights k)

def wolfeOptimum (k : ℕ) : EuclideanSpace ℝ (Option (Coord k)) := Lift.residual (optimum k)

theorem anchor_support_univ (k : ℕ) : Anchor.support (Finset.univ : Finset (Coord k)) = Finset.univ := by
  ext i
  cases i <;> simp

theorem wolfeOptimumWeights_anchor (k : ℕ) :
    wolfeOptimumWeights k none = 1 - (∑ i, terminalWeight k i / ((1+a k)*nnlsWeight k i))/anchorRadius k := by
  simp only [wolfeOptimumWeights,Anchor.weights,terminalNNLSWeights_formula]

theorem wolfeOptimumWeights_vertex (k : ℕ) (i : Coord k) :
    wolfeOptimumWeights k (some i) = terminalWeight k i / ((1+a k)*nnlsWeight k i*anchorRadius k) := by
  rw [wolfeOptimumWeights,Anchor.weights,terminalNNLSWeights_formula,div_div]

theorem wolfeOptimumWeights_anchor_half (k : ℕ) : 1/2 < wolfeOptimumWeights k none := by
  have h := anchor_mass_half k (terminalIndices k) (terminalNNLSWeights k)
    (anchor_projection_bound k _ _ (terminalNNLSWeights_projection k))
  simpa only [wolfeOptimumWeights,Anchor.weights,terminalNNLSWeights_full_sum] using h

theorem wolfeOptimumWeights_nonneg (k : ℕ) (i : Option (Coord k)) : 0 ≤ wolfeOptimumWeights k i := by
  cases i with
  | none => linarith [wolfeOptimumWeights_anchor_half k]
  | some i => exact div_nonneg (terminalNNLSWeights_nonneg k i) (anchorRadius_pos k).le

theorem wolfeOptimumWeights_sum (k : ℕ) : ∑ i, wolfeOptimumWeights k i = 1 := by
  have h := Anchor.weights_sum (anchorRadius k) (Finset.univ : Finset (Coord k)) (terminalNNLSWeights k)
  rwa [anchor_support_univ] at h

theorem wolfeOptimumWeights_point (k : ℕ) :
    ∑ i, wolfeOptimumWeights k i • wolfeVertices k i = wolfeOptimum k := by
  have h := Anchor.weightedPoint_eq (nnlsColumns k) Lift.target (anchorRadius_pos k).ne'
    Finset.univ (terminalNNLSWeights k)
  rw [anchor_support_univ,terminalNNLSWeights_full_point,Lift.spanPoint_sub_target] at h
  exact h

/-- The exact displayed residual formula and positive squared norm. -/
theorem wolfeOptimum_formula (k : ℕ) :
    wolfeOptimum k = (1+a k)⁻¹ • Lift.attach (optimum k) (-a k) ∧
    ‖wolfeOptimum k‖^2 = a k/(1+a k) ∧ 0 < ‖wolfeOptimum k‖^2 := by
  have hn : ‖wolfeOptimum k‖^2 = a k/(1+a k) := by
    rw [wolfeOptimum,Lift.residual_norm_sq,optimum_norm_sq]
  refine ⟨?_,hn,by rw [hn]; exact div_pos (a_pos k) (by linarith [a_pos k])⟩
  ext i
  cases i <;> simp [wolfeOptimum,Lift.residual,Lift.attach,Lift.scale,optimum_norm_sq,mul_comm]

/-- Every literal input vertex satisfies the minimum-norm certificate.
The proof uses the reference geometry and never invokes a Wolfe run. -/
theorem wolfeOptimum_vertex_certificate (k : ℕ) (i : Option (Coord k)) :
    ‖wolfeOptimum k‖^2 ≤ inner ℝ (wolfeVertices k i) (wolfeOptimum k) := by
  have hw := terminalNNLSWeights_projection k
  have hp : weightedPoint (nnlsColumns k) (terminalIndices k) (terminalNNLSWeights k)-Lift.target =
      wolfeOptimum k := by rw [terminalNNLSWeights_point,Lift.spanPoint_sub_target]; rfl
  cases i with
  | none =>
    have h := Anchor.anchor_price hw
    rw [hp] at h
    exact h.ge
  | some i =>
    have h := Anchor.vertex_price hw (anchorRadius k) i
    have hg : 0 ≤ nnlsGradient (nnlsColumns k) Lift.target (terminalIndices k) (terminalNNLSWeights k) i := by
      unfold nnlsGradient
      rw [hp]
      change 0 ≤ inner ℝ (nnlsWeight k i • Lift.column (vertices k i)) (Lift.residual (optimum k))
      rw [real_inner_smul_left,Lift.column_residual,optimum_norm_sq]
      exact mul_nonneg (nnlsWeight_pos k i).le (mul_nonneg (Lift.scale_pos _).le (sub_nonneg.mpr (vertex_inner_optimum k i)))
    rw [hp] at h
    change inner ℝ (wolfeVertices k (some i)) _ - _ = _ at h
    have hh := mul_nonneg (anchorRadius_pos k).le hg
    linarith

theorem wolfeOptimum_mem_convexHull (k : ℕ) : wolfeOptimum k ∈ convexHull ℝ (Set.range (wolfeVertices k)) :=
  mem_convexHull_of_exists_fintype (wolfeOptimumWeights k) (wolfeVertices k)
    (wolfeOptimumWeights_nonneg k) (wolfeOptimumWeights_sum k) (fun i => Set.mem_range_self i)
    (wolfeOptimumWeights_point k)

/-- Full global optimum certificate, including membership, uniqueness,
and explicit nonnegative barycentric weights; no trajectory assumptions. -/
theorem wolfe_optimum_certificate (k : ℕ) :
    (∀ i, 0 ≤ wolfeOptimumWeights k i) ∧ (∑ i, wolfeOptimumWeights k i = 1) ∧
    (∑ i, wolfeOptimumWeights k i • wolfeVertices k i = wolfeOptimum k) ∧
    wolfeOptimum k ∈ convexHull ℝ (Set.range (wolfeVertices k)) ∧
    (∀ i, ‖wolfeOptimum k‖^2 ≤ inner ℝ (wolfeVertices k i) (wolfeOptimum k)) ∧
    (∀ v ∈ convexHull ℝ (Set.range (wolfeVertices k)), ‖wolfeOptimum k‖ ≤ ‖v‖) ∧
    (∀ v ∈ convexHull ℝ (Set.range (wolfeVertices k)), ‖v‖ ≤ ‖wolfeOptimum k‖ → v = wolfeOptimum k) := by
  have hcert : ∀ v ∈ Set.range (wolfeVertices k), ‖wolfeOptimum k‖^2 ≤ inner ℝ v (wolfeOptimum k) := by
    rintro v ⟨i,rfl⟩
    exact wolfeOptimum_vertex_certificate k i
  refine ⟨wolfeOptimumWeights_nonneg k,wolfeOptimumWeights_sum k,wolfeOptimumWeights_point k,
    wolfeOptimum_mem_convexHull k,wolfeOptimum_vertex_certificate k,?_,?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (history_inner_ge hcert v hv)
    nlinarith [sq_nonneg ‖v-wolfeOptimum k‖,norm_nonneg v,norm_nonneg (wolfeOptimum k)]
  · exact fun v hv hn => eq_of_history_and_norm_le hcert hv hn

end
end SPLP.Simplex

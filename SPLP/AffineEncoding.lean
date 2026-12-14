/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LeastSquaresEncoding

namespace SPLP.Encoding
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def liftedMatrix (A : Matrix ι κ ℤ) : Matrix (Option ι) κ ℤ :=
  fun i j => i.elim 1 (fun r => A r j)

def liftedTarget : Option ι → ℤ := fun i => i.elim 1 (fun _ => 0)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem intColumns_liftedMatrix (A : Matrix ι κ ℤ) :
    intColumns (liftedMatrix A) = Lift.column ∘ intColumns A := by
  funext j
  ext i
  cases i <;> simp [intColumns, liftedMatrix, Lift.column, Lift.attach]

omit [Fintype ι] in
theorem intVector_liftedTarget : intVector (liftedTarget : Option ι → ℤ) = Lift.target := by
  ext i
  cases i <;> simp [intVector, liftedTarget, Lift.target, Lift.attach]

def minorBound (m s H : ℕ) : ℕ := s.factorial * (m * H ^ 2) ^ s

/-- Uniform encoding of the actual affine minimizer and its coefficients.
The Cramer determinant is normalized before bounding affine quantities. -/
theorem affine_projection_encoding (A : Matrix ι κ ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hp : AffineIndependent ℝ (intColumns A))
    (w : κ → ℝ) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hw : ∑ i, w i • intColumns A i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range (intColumns A)), ‖y‖ ≤ ‖v‖) :
    CommonFractionBound w
      (Fintype.card κ * minorBound (Fintype.card ι + 1) (Fintype.card κ) H) ∧
    CommonFractionBound (fun i => y i)
      (Fintype.card κ * H * minorBound (Fintype.card ι + 1) (Fintype.card κ) H) := by
  let u : κ → ℝ := fun i => Lift.scale y * w i
  have hl := Lift.affine_minimum_lifts (intColumns A) w hs hw hmin
  have hu : ∀ z : κ → ℝ,
      ‖(∑ i, u i • intColumns (liftedMatrix A) i) - intVector (liftedTarget : Option ι → ℤ)‖ ≤
      ‖(∑ i, z i • intColumns (liftedMatrix A) i) - intVector (liftedTarget : Option ι → ℤ)‖ := by
    intro z
    simp only [intColumns_liftedMatrix, intVector_liftedTarget, Function.comp_apply, u]
    rw [hl.1, Lift.spanPoint_sub_target]
    exact hl.2.1 z
  have hplift : LinearIndependent ℝ (intColumns (liftedMatrix A)) := by
    rw [intColumns_liftedMatrix]
    exact Lift.columns_independent _ hp
  have hheight : ∀ i j, ((liftedMatrix A) i j).natAbs ≤ H := by
    intro i j
    cases i with
    | none => simpa [liftedMatrix] using hH
    | some r => exact hA r j
  have htarget : ∀ i : Option ι, (liftedTarget i).natAbs ≤ H := by
    intro i
    cases i with
    | none => simpa [liftedTarget] using hH
    | some j => simp [liftedTarget]
  have he := integer_leastSquares_common (liftedMatrix A) liftedTarget H hplift hheight htarget u hu
  change CommonFractionBound u (minorBound (Fintype.card (Option ι)) (Fintype.card κ) H) at he
  rw [Fintype.card_option] at he
  have hsum : (∑ i, u i) = Lift.scale y := by simp [u, ← Finset.mul_sum, hs]
  have hpos : 0 < ∑ i, u i := by rw [hsum]; exact Lift.scale_pos y
  have hnorm : (fun i => u i / (∑ j, u j)) = w := by
    funext i
    rw [hsum]
    exact mul_div_cancel_left₀ (w i) (Lift.scale_pos y).ne'
  constructor
  · simpa only [hnorm] using he.normalize hpos
  · have hy := he.normalize_linearImage hpos A hH hA
    simp only [show ∀ j, u j / (∑ k, u k) = w j from congrFun hnorm] at hy
    have hpoint : (fun i => ∑ j, (A i j : ℝ) * w j) = fun i => y i := by
      funext i
      have h := congrArg (fun z : EuclideanSpace ℝ ι => z i) hw
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        intColumns, WithLp.ofLp_toLp, mul_comm] using h
    rwa [hpoint] at hy

def projectionBound (d H : ℕ) : ℕ := (d + 1) * H * minorBound (d + 1) (d + 1) H

/-- The ambient dimension bounds the support size, giving one height bound
valid for every affinely independent subset of the input vertices. -/
theorem affine_projection_uniform (A : Matrix ι κ ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hp : AffineIndependent ℝ (intColumns A))
    (w : κ → ℝ) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hw : ∑ i, w i • intColumns A i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range (intColumns A)), ‖y‖ ≤ ‖v‖) :
    CommonFractionBound w (projectionBound (Fintype.card ι) H) ∧
    CommonFractionBound (fun i => y i) (projectionBound (Fintype.card ι) H) := by
  have h := affine_projection_encoding A H hH hA hp w hs hw hmin
  have hc : Fintype.card κ ≤ Fintype.card ι + 1 := by
    have hh := (Lift.columns_independent _ hp).fintype_card_le_finrank
    simpa only [finrank_euclideanSpace, Fintype.card_option] using hh
  have hK : 1 ≤ (Fintype.card ι + 1) * H ^ 2 := by
    have hh := Nat.mul_le_mul (show 1 ≤ Fintype.card ι + 1 by omega) (one_le_pow₀ hH (n := 2))
    simpa only [one_mul] using hh
  have hB : minorBound (Fintype.card ι + 1) (Fintype.card κ) H ≤
      minorBound (Fintype.card ι + 1) (Fintype.card ι + 1) H := minor_bound_mono hc hK
  have hfactor : Fintype.card ι + 1 ≤ (Fintype.card ι + 1) * H := by
    simpa only [mul_one] using Nat.mul_le_mul_left (Fintype.card ι + 1) hH
  exact ⟨h.1.mono (Nat.mul_le_mul (hc.trans hfactor) hB),
    h.2.mono (Nat.mul_le_mul (Nat.mul_le_mul_right H hc) hB)⟩

def IntegerVectorBound (x : EuclideanSpace ℝ ι) (H : ℕ) : Prop :=
  ∃ a : ι → ℤ, ∀ i, (a i).natAbs ≤ H ∧ (a i : ℝ) = x i

/-- Version for arbitrary actual vertex listings, with no supplied rational
coefficient formula or preselected affine minimum. -/
theorem affine_projection_of_integer_vertices (p : κ → EuclideanSpace ℝ ι) (H : ℕ) (hH : 1 ≤ H)
    (hint : ∀ j, IntegerVectorBound (p j) H) (hp : AffineIndependent ℝ p)
    (w : κ → ℝ) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hw : ∑ i, w i • p i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖) :
    CommonFractionBound w (projectionBound (Fintype.card ι) H) ∧
    CommonFractionBound (fun i => y i) (projectionBound (Fintype.card ι) H) := by
  let A : Matrix ι κ ℤ := fun i j => (hint j).choose i
  have hA : ∀ i j, (A i j).natAbs ≤ H := fun i j => ((hint j).choose_spec i).1
  have heq : intColumns A = p := by
    funext j
    ext i
    exact ((hint j).choose_spec i).2
  apply affine_projection_uniform A H hH hA
  · rwa [heq]
  · exact hs
  · rwa [heq]
  · rwa [heq]

end
end SPLP.Encoding

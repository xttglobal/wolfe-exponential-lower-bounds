/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteProjectionCertificate

namespace SPLP.RationalCertificate
noncomputable section
variable {d ι : Type} [Fintype d]

def vector (x : d → ℚ) : EuclideanSpace ℝ d := WithLp.toLp 2 (fun j => (x j : ℝ))

def dot (x y : d → ℚ) : ℚ := ∑ j, x j * y j

def point (p : ι → d → ℚ) (A : Finset ι) (w : ι → ℚ) : d → ℚ :=
  fun j => ∑ i ∈ A, w i * p i j

theorem inner_vector (x y : d → ℚ) :
    inner ℝ (vector x) (vector y) = (dot x y : ℝ) := by
  simp [vector, dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem norm_sq_vector (x : d → ℚ) : ‖vector x‖ ^ 2 = (dot x x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_vector]

theorem weightedPoint_vector (p : ι → d → ℚ) (A : Finset ι) (w : ι → ℚ) :
    weightedPoint (fun i => vector (p i)) A (fun i => (w i : ℝ)) = vector (point p A w) := by
  ext j
  simp [weightedPoint, vector, point]

theorem vector_injective : Function.Injective (vector : (d → ℚ) → EuclideanSpace ℝ d) := by
  intro x y he
  funext j
  have hj := congrArg (fun v : EuclideanSpace ℝ d => v j) he
  change (x j : ℝ) = (y j : ℝ) at hj
  exact_mod_cast hj

/-- A decidable certificate over rational coordinates, with no real-valued
optimization premise. Its interpretation is the existing Euclidean model. -/
def Projection (p : ι → d → ℚ) (A : Finset ι) (z : ι → ℚ) : Prop :=
  (∑ i ∈ A, z i = 1) ∧
    ∀ i ∈ A, dot (p i) (point p A z) = dot (point p A z) (point p A z)

/-- Supply a previously computed rational point to avoid repeatedly
expanding the same weighted sum inside every stationarity identity. -/
theorem projection_of_point (p : ι → d → ℚ) (A : Finset ι) (z : ι → ℚ) (y : d → ℚ)
    (hs : ∑ i ∈ A, z i = 1) (hy : point p A z = y)
    (hn : ∀ i ∈ A, dot (p i) y = dot y y) : Projection p A z := by
  exact ⟨hs, fun i hi => by rw [hy]; exact hn i hi⟩

theorem Projection.real {p : ι → d → ℚ} {A : Finset ι} {z : ι → ℚ}
    (h : Projection p A z) :
    FiniteProjectionCertificate (fun i => vector (p i)) A (fun i => (z i : ℝ)) := by
  constructor
  · exact_mod_cast h.1
  · intro i hi
    rw [weightedPoint_vector, inner_vector, norm_sq_vector]
    exact_mod_cast h.2 i hi

def mix (w z : ι → ℚ) (θ : ℚ) : ι → ℚ := fun i => (1 - θ) * w i + θ * z i

theorem cast_mix (w z : ι → ℚ) (θ : ℚ) :
    (fun i => (mix w z θ i : ℝ)) =
      mixWeights (fun i => (w i : ℝ)) (fun i => (z i : ℝ)) (θ : ℝ) := by
  funext i
  simp [mix, mixWeights]

end
end SPLP.RationalCertificate

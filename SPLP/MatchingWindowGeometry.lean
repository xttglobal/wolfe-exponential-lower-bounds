/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowChain
import SPLP.BlockReduction
import SPLP.MatchingBase

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k ⊕ Fin k)

def setFunction (c : ℝ) (k : ℕ) : Finset (Fin k ⊕ Fin k) → ℝ :=
  Block.setFunction 1 (fun j => c ^ (j.val + 1)) 0

def embed (k : ℕ) : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] Space k := Block.embedding 0
def coordinates (k : ℕ) : Space k → EuclideanSpace ℝ (Fin k) := Block.coordinates 0
def vertex (c : ℝ) (k : ℕ) := embed k ∘ Window.boxVertices c k
def start (c : ℝ) (k : ℕ) : Space k := vertex c k ∅

theorem setFunction_succ (c : ℝ) (b : ℕ) : setFunction c (b + 1) = Matching.setFunction c b := rfl

theorem setFunction_submodular {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (S T : Finset (Fin k ⊕ Fin k)) :
    setFunction c k (S ∪ T) + setFunction c k (S ∩ T) ≤ setFunction c k S + setFunction c k T := by
  apply Block.setFunction_submodular
  intro j
  change 0 ≤ 1 + c ^ (j.val + 1)
  positivity

theorem embed_zero (k : ℕ) : embed k 0 = 0 := by
  ext i
  cases i <;> simp [embed]

theorem coordinates_embed (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) : coordinates k (embed k x) = x :=
  Block.coordinates_embedding _ _

theorem embed_inner (k : ℕ) (x y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (embed k x) (embed k y) = 2 * inner ℝ x y := by
  simpa [embed] using Block.inner_embedding (0 : Fin k → ℝ) x y

theorem embed_norm_sq (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) : ‖embed k x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using embed_inner k x x

theorem base_eq_image (c : ℝ) (k : ℕ) :
    basePolytope (setFunction c k) = embed k ''
      {x : EuclideanSpace ℝ (Fin k) | ∀ j, -c ^ (j.val + 1) ≤ x j ∧ x j ≤ 1} := by
  rw [setFunction, Block.basePolytope_eq_image]
  congr 1
  ext x
  simp [Block.coordinateBox]

theorem zero_mem_base {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : (0 : Space k) ∈ basePolytope (setFunction c k) := by
  rw [base_eq_image]
  refine ⟨0, ?_, embed_zero k⟩
  intro j
  change -c ^ (j.val + 1) ≤ 0 ∧ (0 : ℝ) ≤ 1
  exact ⟨neg_nonpos.mpr (pow_nonneg hc _), by norm_num⟩

theorem endpoint_range (c : ℝ) (k : ℕ) :
    {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j = -c ^ (j.val + 1) ∨ x j = 1} =
      Set.range (Window.boxVertices c k) := by
  ext x
  constructor
  · intro hx
    let S := Finset.univ.filter (fun j : Fin k => x j = -c ^ (j.val + 1))
    refine ⟨S, ?_⟩
    ext j
    by_cases hj : x j = -c ^ (j.val + 1)
    · simp [Window.boxVertices, Window.cubeVertex, Counter.width, S, hj]
    · have he := (hx j).resolve_left hj
      have hjS : j ∉ S := by simpa [S] using hj
      simpa only [Window.boxVertices, Window.cubeVertex, PiLp.toLp_apply, if_neg hjS, sub_zero]
        using he.symm
  · rintro ⟨S, rfl⟩ j
    by_cases hj : j ∈ S
    · exact Or.inl (by simp [Window.boxVertices, Window.cubeVertex, Counter.width, hj])
    · exact Or.inr (by simp [Window.boxVertices, Window.cubeVertex, hj])

theorem base_vertices {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (basePolytope (setFunction c k)).extremePoints ℝ = Set.range (vertex c k) := by
  rw [setFunction, Block.basePolytope_extremePoints _ _ _ (by
    intro j
    change 0 ≤ 1 + c ^ (j.val + 1)
    positivity)]
  simp only [Pi.zero_apply, zero_div, zero_sub, Pi.one_apply, sub_zero]
  rw [endpoint_range, ← Set.range_comp]
  rfl

/-- Vertex-valued linear optimization on the literal subset-inequality base. -/
def IsBaseLinopt (c : ℝ) (k : ℕ) (o : Space k → Space k) : Prop :=
  ∀ y, o y ∈ (basePolytope (setFunction c k)).extremePoints ℝ ∧
    ∀ z ∈ basePolytope (setFunction c k), inner ℝ (o y) y ≤ inner ℝ z y

def boxOracle (k : ℕ) (o : Space k → Space k) : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
  Block.coordinateOracle 0 o

theorem oracle_correspondence {c : ℝ} {k : ℕ} {o : Space k → Space k} (ho : IsBaseLinopt c k o)
    (x : EuclideanSpace ℝ (Fin k)) : o (embed k x) = embed k (boxOracle k o x) :=
  Block.coordinateOracle_correspondence o (fun y => (ho y).1.1) x

theorem boxOracle_linopt {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {o : Space k → Space k}
    (ho : IsBaseLinopt c k o) : IsVertexLinopt (Window.boxVertices c k) (boxOracle k o) := by
  intro x
  have hm := (ho (embed k x)).1
  rw [base_vertices hc] at hm
  obtain ⟨S, hS⟩ := hm
  have he : boxOracle k o x = Window.boxVertices c k S := by
    change coordinates k (o (embed k x)) = _
    rw [← hS]
    exact coordinates_embed k _
  refine ⟨⟨S, he.symm⟩, ?_⟩
  intro T
  have hT : vertex c k T ∈ basePolytope (setFunction c k) := by
    have hh : vertex c k T ∈ (basePolytope (setFunction c k)).extremePoints ℝ := by
      rw [base_vertices hc]
      exact Set.mem_range_self T
    exact hh.1
  have hh := (ho (embed k x)).2 _ hT
  change inner ℝ (o (embed k x)) (embed k x) ≤ inner ℝ (embed k (Window.boxVertices c k T)) (embed k x) at hh
  rw [oracle_correspondence ho, embed_inner, embed_inner] at hh
  linarith

end
end SPLP.MatchingWindow

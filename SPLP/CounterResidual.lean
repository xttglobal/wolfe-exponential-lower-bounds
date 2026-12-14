/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineResidual
import SPLP.CounterProjection

namespace SPLP.Counter
noncomputable section

/-- Exactly the nonempty subsets in an arbitrary finite family C. -/
def ResidualIndex {b : ℕ} (C : Finset (Finset (Fin (b+1)))) :=
  {S : Finset (Fin (b+1)) // S ∈ C ∧ S ≠ ∅}

instance {b : ℕ} (C : Finset (Finset (Fin (b+1)))) : Fintype (ResidualIndex C) :=
  inferInstanceAs (Fintype {S : Finset (Fin (b+1)) // S ∈ C ∧ S ≠ ∅})

/-- The complete actual vertex set associated with C. -/
def residualVertexSet (c : ℝ) {b : ℕ} (C : Finset (Finset (Fin (b+1)))) :
    Set (EuclideanSpace ℝ (Fin (b+1))) := vertex (widths c b) '' (↑C : Set _)

/-- The anchored indexing covers exactly all vertices of C, with no extra vertices. -/
theorem residual_vertices_range (c : ℝ) {b : ℕ} (C : Finset (Finset (Fin (b+1))))
    (hC : ∅ ∈ C) :
    Set.range (Residual.vertices (vertex (widths c b) ∅)
      (fun S : ResidualIndex C => supportColumn c b S.val)) = residualVertexSet c C := by
  have hs (S : Finset (Fin (b+1))) :
      vertex (widths c b) ∅ - supportColumn c b S = vertex (widths c b) S := by
    rw [supportColumn_eq_sub]
    abel
  ext v
  constructor
  · rintro ⟨S | S,rfl⟩
    · exact ⟨∅,hC,rfl⟩
    · exact ⟨S.val,S.property.1,(hs S.val).symm⟩
  · rintro ⟨S,hS,rfl⟩
    by_cases h : S=∅
    · subst S
      exact ⟨none,rfl⟩
    · exact ⟨some (⟨S,hS,h⟩ : ResidualIndex C),hs S⟩

/-- The residual dot product is the literal weighted coordinate sum x(T). -/
theorem supportColumn_inner (c : ℝ) (b : ℕ) (T : Finset (Fin (b+1)))
    (y : EuclideanSpace ℝ (Fin (b+1))) :
    inner ℝ (supportColumn c b T) y = ∑ r ∈ T, widths c b r * y r := by
  simp [supportColumn,PiLp.inner_apply,RCLike.inner_apply,mul_comm]

/-- Exact price gaps and the improving test for every subset, not only generated ones. -/
theorem residual_price_gap (c : ℝ) (b : ℕ)
    (y : EuclideanSpace ℝ (Fin (b+1)))
    (hy : ‖y‖^2 = inner ℝ (vertex (widths c b) ∅) y)
    (T : Finset (Fin (b+1))) :
    inner ℝ (vertex (widths c b) T) y - ‖y‖^2 = -inner ℝ (supportColumn c b T) y ∧
    (inner ℝ (vertex (widths c b) T) y < ‖y‖^2 ↔ 0 < inner ℝ (supportColumn c b T) y) := by
  have hg : inner ℝ (vertex (widths c b) T) y - ‖y‖^2 = -inner ℝ (supportColumn c b T) y := by
    rw [supportColumn_eq_sub,inner_sub_left,← hy]
    ring
  exact ⟨hg,by constructor <;> intro h <;> linarith⟩

/-- The actual lower-at-zero linopt oracle uses both equivalent sign sets and
 maximizes the weighted support sum over every subset. -/
theorem residual_oracle {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (y : EuclideanSpace ℝ (Fin (b+1)))
    (hy : ‖y‖^2 = inner ℝ (vertex (widths c b) ∅) y) :
    (Finset.univ.filter (fun r => 0 ≤ y r) =
      Finset.univ.filter (fun r => 0 ≤ widths c b r * y r)) ∧
    boxOracle c b y = vertex (widths c b) (Finset.univ.filter (fun r => 0 ≤ y r)) ∧
    ∀ T : Finset (Fin (b+1)), (∑ r ∈ T, widths c b r * y r) ≤
      ∑ r ∈ Finset.univ.filter (fun r => 0 ≤ y r), widths c b r * y r := by
  refine ⟨?_,rfl,?_⟩
  · ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (mul_nonneg_iff_of_pos_left (width_pos hc (r.val+1))).symm
  · intro T
    have h := (boxOracle_minimizes hc b y).2 _ (vertex_mem_box hc b T)
    have hT := vertex_inner_sub (widths c b) T y hy.symm
    have hS := vertex_inner_sub (widths c b) (Finset.univ.filter (fun r => 0 ≤ y r)) y hy.symm
    unfold boxOracle at h
    linarith

/-- A zero coordinate forces two distinct global linopt minimizers on the
 box. No binary-adjacency assumption is needed. -/
theorem linopt_tie_of_zero {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (y : EuclideanSpace ℝ (Fin (b+1)))
    (hy : ‖y‖^2 = inner ℝ (vertex (widths c b) ∅) y)
    (j : Fin (b+1)) (hj : y j=0) :
    ∃ v ∈ box c b, v ≠ boxOracle c b y ∧
      inner ℝ v y = inner ℝ (boxOracle c b y) y := by
  let S := Finset.univ.filter (fun r => 0 ≤ y r)
  have hjS : j ∈ S := by simp [S,hj]
  refine ⟨vertex (widths c b) (S.erase j),vertex_mem_box hc b _,?_,?_⟩
  · intro he
    have h := congrArg (fun v => v j) he
    have hd : 0 < widths c b j := width_pos hc _
    change (1-if j ∈ S.erase j then widths c b j else 0) =
      (1-if j ∈ S then widths c b j else 0) at h
    simp only [Finset.notMem_erase,if_false,if_pos hjS,sub_zero] at h
    linarith
  · have hs := Finset.sum_erase_add S (fun r => widths c b r*y r) hjS
    rw [hj,mul_zero,add_zero] at hs
    have h₁ := vertex_inner_sub (widths c b) (S.erase j) y hy.symm
    have h₂ := vertex_inner_sub (widths c b) S y hy.symm
    change inner ℝ (vertex (widths c b) (S.erase j)) y = inner ℝ (vertex (widths c b) S) y
    rw [hs] at h₁
    linarith

/-- Full residual-form lemma for an arbitrary finite family containing the
 empty subset. The nonempty coefficients are constructed uniquely from the
 normal equations; the empty coefficient is exactly 1 minus their sum.
 All five printed clauses concern the actual affine hull and actual oracle. -/
theorem residual_form {c : ℝ} (hc : 0 ≤ c) {b : ℕ}
    (C : Finset (Finset (Fin (b+1)))) (hC : ∅ ∈ C)
    (hA : LinearIndependent ℝ (fun S : ResidualIndex C => supportColumn c b S.val)) :
    let A := fun S : ResidualIndex C => supportColumn c b S.val
    let u := vertex (widths c b) ∅
    AffineIndependent ℝ (fun v : residualVertexSet c C => (v : EuclideanSpace ℝ (Fin (b+1)))) ∧
    (∃! a : ResidualIndex C → ℝ, ∀ S, inner ℝ (A S) (Residual.point u A a) = 0) ∧
    ∀ a : ResidualIndex C → ℝ, (∀ S, inner ℝ (A S) (Residual.point u A a) = 0) →
      let y := Residual.point u A a
      (Residual.weights a none = 1-∑ S, a S) ∧
      (∑ S, Residual.weights a S = 1) ∧
      (∑ S, Residual.weights a S • Residual.vertices u A S = y) ∧
      y ∈ affineSpan ℝ (residualVertexSet c C) ∧
      (∀ v ∈ affineSpan ℝ (residualVertexSet c C), ‖y‖ ≤ ‖v‖) ∧
      (∀ v ∈ affineSpan ℝ (residualVertexSet c C), ‖v‖ ≤ ‖y‖ → v=y) ∧
      ‖y‖^2 = inner ℝ u y ∧
      (∀ T : Finset (Fin (b+1)),
        inner ℝ (vertex (widths c b) T) y - ‖y‖^2 = -inner ℝ (supportColumn c b T) y ∧
        (inner ℝ (vertex (widths c b) T) y < ‖y‖^2 ↔ 0 < inner ℝ (supportColumn c b T) y) ∧
        inner ℝ (supportColumn c b T) y = ∑ r ∈ T, widths c b r * y r) ∧
      (Finset.univ.filter (fun r => 0 ≤ y r) =
        Finset.univ.filter (fun r => 0 ≤ widths c b r * y r)) ∧
      boxOracle c b y = vertex (widths c b) (Finset.univ.filter (fun r => 0 ≤ y r)) ∧
      (∀ T : Finset (Fin (b+1)), (∑ r ∈ T, widths c b r * y r) ≤
        ∑ r ∈ Finset.univ.filter (fun r => 0 ≤ y r), widths c b r * y r) ∧
      (IsCorralAt (residualVertexSet c C) y ↔ ∀ S, 0 < Residual.weights a S) := by
  dsimp only
  have hr := residual_vertices_range c C hC
  have hp := Residual.vertices_affineIndependent (vertex (widths c b) ∅) hA
  refine ⟨?_,Residual.normal_exists_unique _ hA,?_⟩
  · have h := hp.range
    rwa [hr] at h
  · intro a hn
    have hm := Residual.affine_minimum _ _ a hn
    rw [hr] at hm
    have hs := Residual.point_stationarity _ _ a hn
    have ho := residual_oracle hc b _ hs
    have hcor := Residual.corral_iff _ hA a hn
    rw [hr] at hcor
    refine ⟨rfl,Residual.weights_sum a,Residual.weights_combination _ _ a,
      hm.1,hm.2.1,hm.2.2,hs,?_,ho.1,ho.2.1,ho.2.2,hcor⟩
    intro T
    have hg := residual_price_gap c b _ hs T
    exact ⟨hg.1,hg.2,supportColumn_inner c b T _⟩

end
end SPLP.Counter

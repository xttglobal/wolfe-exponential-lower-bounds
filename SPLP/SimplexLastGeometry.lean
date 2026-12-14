/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastPrices

namespace SPLP.Simplex
noncomputable section

/-- The literal p,r,s family on which the last minor correction operates. -/
def lastFamily (k : ℕ) (i : Fin 3) : Space (k+1) := vertices (k+1) (some (Fin.last k,i))

def lastPair : Finset (Fin 3) := {1,2}

def lastProjectionWeights (i : Fin 3) : ℝ := if i=0 then 0 else 1/2

def lastWarmWeights (k : ℕ) : Fin 3 → ℝ :=
  ![Reset.theta (a k) (height (k+1)) (oscillation (k+1)),0,
    1-Reset.theta (a k) (height (k+1)) (oscillation (k+1))]

def lastPoint (k : ℕ) : Space (k+1) :=
  EuclideanSpace.single (some (Fin.last k,0)) (height (k+1))

theorem lastFamily_affineIndependent (k : ℕ) : AffineIndependent ℝ (lastFamily k) := by
  have hi : Function.Injective (fun i : Fin 3 => (some (Fin.last k,i) : Coord (k+1))) := by
    intro i j h
    simpa using h
  exact ((vertices_linearIndependent (k+1)).comp _ hi).affineIndependent

theorem lastProjectionWeights_sum : ∑ i,lastProjectionWeights i=1 := by
  rw [Fin.sum_univ_three]
  change (0:ℝ)+1/2+1/2=1
  norm_num

theorem lastProjectionWeights_nonneg (i : Fin 3) : 0≤lastProjectionWeights i := by
  unfold lastProjectionWeights
  split_ifs <;> norm_num

theorem lastProjectionWeights_pair_sum : ∑ i∈lastPair,lastProjectionWeights i=1 := by
  rw [lastPair,Finset.sum_pair (by decide : (1 : Fin 3)≠2)]
  change (1/2:ℝ)+1/2=1
  norm_num

theorem lastProjectionWeights_pair_pos : ∀ i∈lastPair,0<lastProjectionWeights i := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · change (0:ℝ)<1/2
    norm_num
  · have he : i=2 := Finset.mem_singleton.mp hi
    subst i
    change (0:ℝ)<1/2
    norm_num

theorem lastWarmWeights_sum (k : ℕ) : ∑ i,lastWarmWeights k i=1 := by
  simp [Fin.sum_univ_three,lastWarmWeights]

theorem lastWarmWeights_nonneg (k : ℕ) (i : Fin 3) : 0≤lastWarmWeights k i := by
  have ht := Reset.theta_bounds (h := height (k+1)) (a_pos k) (parameter_slack k).2.2.2.2
  fin_cases i
  · exact ht.1.le
  · norm_num [lastWarmWeights]
  · exact (sub_pos.mpr ht.2).le

theorem lastWarmWeights_point (k : ℕ) : weightedPoint (lastFamily k) Finset.univ (lastWarmWeights k)=psPoint k := by
  rw [psPoint_formula]
  simp [weightedPoint,Fin.sum_univ_three,lastWarmWeights,lastFamily,add_comm]

theorem lastProjectionWeights_point (k : ℕ) :
    weightedPoint (lastFamily k) Finset.univ lastProjectionWeights=lastPoint k := by
  simp only [weightedPoint,Fin.sum_univ_three,lastProjectionWeights,lastFamily,
    Fin.reduceEq,if_true,if_false,vertices_p,vertices_r,vertices_s,zero_smul,zero_add]
  dsimp only [r,s,lastPoint,Fin.val_last]
  module

theorem lastProjectionWeights_pair_point (k : ℕ) :
    weightedPoint (lastFamily k) lastPair lastProjectionWeights=lastPoint k := by
  rw [weightedPoint,lastPair,Finset.sum_pair (by decide : (1 : Fin 3)≠2)]
  change (1/2:ℝ) • r (Fin.last k)+(1/2:ℝ) • s (Fin.last k)=lastPoint k
  dsimp only [r,s,lastPoint,Fin.val_last]
  module

theorem lastPoint_midpoint (k : ℕ) : lastPoint k=(1/2:ℝ) • (r (Fin.last k)+s (Fin.last k)) := by
  dsimp [r,s,lastPoint]
  module

theorem lastFamily_height (k : ℕ) (i : Fin 3) :
    lastFamily k i (some (Fin.last k,0))=height (k+1) := by
  fin_cases i <;> simp [lastFamily,vertices,p,r,s,prefixOptimum]

theorem lastFamily_stationarity (k : ℕ) (i : Fin 3) :
    inner ℝ (lastFamily k i) (lastPoint k)=(height (k+1))^2 := by
  rw [real_inner_comm]
  simp only [lastPoint,EuclideanSpace.inner_single_left,conj_trivial,lastFamily_height]
  ring

theorem lastPoint_norm_sq (k : ℕ) : ‖lastPoint k‖^2=(height (k+1))^2 := by
  simp [lastPoint,Real.norm_eq_abs,sq_abs]

theorem last_projection_data (k : ℕ) :
    AffineProjectionOn (lastFamily k) Finset.univ lastProjectionWeights ∧
    (∀ x∈affineSpan ℝ (Set.range (lastFamily k)),‖x‖≤‖lastPoint k‖ → x=lastPoint k) := by
  have h := Reset.affine_projection_of_stationarity (lastFamily k) lastProjectionWeights
    lastProjectionWeights_sum ((height (k+1))^2) (fun i => by
      change inner ℝ (lastFamily k i) (weightedPoint (lastFamily k) Finset.univ lastProjectionWeights)=_
      rw [lastProjectionWeights_point]
      exact lastFamily_stationarity k i)
  refine ⟨h.1,?_⟩
  have he : (∑ i,lastProjectionWeights i • lastFamily k i)=lastPoint k := lastProjectionWeights_point k
  simpa only [he] using h.2

theorem last_projection_unique (k : ℕ) {z : Fin 3 → ℝ}
    (hz : AffineProjectionOn (lastFamily k) Finset.univ z) : z=lastProjectionWeights := by
  funext i
  apply projection_weights_eq (lastFamily_affineIndependent k) hz lastProjectionWeights_sum _ i (Finset.mem_univ i)
  simpa only [maintainedSet_univ,lastProjectionWeights_point] using (last_projection_data k).2

theorem last_pair_corral (k : ℕ) : IsCorralAt (maintainedSet (lastFamily k) lastPair) (lastPoint k) := by
  have h := corral_on_of_positive_stationarity (lastFamily k) (lastFamily_affineIndependent k)
    lastPair lastProjectionWeights lastProjectionWeights_pair_sum lastProjectionWeights_pair_pos
    ((height (k+1))^2) (fun i _ => by rw [lastProjectionWeights_pair_point];exact lastFamily_stationarity k i)
  rwa [lastProjectionWeights_pair_point] at h

theorem lastPair_set (k : ℕ) : maintainedSet (lastFamily k) lastPair={r (Fin.last k),s (Fin.last k)} := by
  ext x
  simp [maintainedSet,lastPair,lastFamily,eq_comm]

end
end SPLP.Simplex

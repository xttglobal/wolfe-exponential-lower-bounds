/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReference
import SPLP.FullCorrection
import Mathlib.Analysis.Convex.Combination

namespace SPLP.Simplex
noncomputable section

theorem sum_fin_prefix {k l : ℕ} (hl : l≤k) (f : ℕ → ℝ) :
    (∑ j∈Finset.univ.filter (fun j : Fin k => j.val<l), f j.val) =
      ∑ j∈Finset.range l, f j := by
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have hjl := Finset.mem_range.mp hj
    exact ⟨⟨j,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjl⟩,rfl⟩
  · intro j hj
    rfl

theorem square_power_eight (j : ℕ) : ((8:ℝ)^j)^2 = (64:ℝ)^j := by
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
  norm_num

/-- Every padded old optimum has product a_k with the level-k optimum. -/
theorem prefixOptimum_inner_optimum {k l : ℕ} (hl : l≤k) :
    inner ℝ (prefixOptimum k l) (optimum k) = a k := by
  have hcoord : inner ℝ (prefixOptimum k l) (optimum k) =
      a l*a k+(∑ j∈Finset.univ.filter (fun j : Fin k => j.val<l),
        (64:ℝ)^(j.val+1))*a l*a k := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_option,
      Fintype.sum_prod_type,Fin.sum_univ_three,prefixOptimum_none,optimum_none,
      prefixOptimum_some,optimum_some]
    simp only [true_and,if_true,Fin.reduceEq,false_and,if_false,mul_zero,
      add_zero]
    rw [Finset.sum_filter,Finset.sum_mul,Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · rw [← square_power_eight]
        ring
      · ring
  rw [hcoord,sum_fin_prefix hl (fun j => (64:ℝ)^(j+1))]
  have hm : 1+∑ j∈Finset.range l,(64:ℝ)^(j+1) = mass l := by
    rw [mass,Finset.sum_range_succ']
    simp [add_comm]
  calc
    _ = (a l*(1+∑ j∈Finset.range l,(64:ℝ)^(j+1)))*a k := by ring
    _ = a k := by rw [hm,a_mul_mass,one_mul]

theorem optimum_norm_sq (k : ℕ) : ‖optimum k‖^2=a k := by
  simpa only [optimum,real_inner_self_eq_norm_sq] using
    (prefixOptimum_inner_optimum (k := k) le_rfl)

theorem base_inner_optimum (k : ℕ) : inner ℝ (base k) (optimum k)=a k := by
  simp [base,EuclideanSpace.inner_single_left]

theorem r_inner_optimum {k : ℕ} (j : Fin k) : inner ℝ (r j) (optimum k)=a k := by
  simp only [r,inner_add_left,EuclideanSpace.inner_single_left,
    conj_trivial,optimum_some,if_true,Fin.reduceEq,if_false,mul_zero,add_zero]
  rw [← mul_assoc,height_times_power,one_mul]

theorem s_inner_optimum {k : ℕ} (j : Fin k) : inner ℝ (s j) (optimum k)=a k := by
  simp only [s,inner_sub_left,EuclideanSpace.inner_single_left,
    conj_trivial,optimum_some,if_true,Fin.reduceEq,if_false,mul_zero,sub_zero]
  rw [← mul_assoc,height_times_power,one_mul]

theorem p_inner_optimum {k : ℕ} (j : Fin k) : inner ℝ (p j) (optimum k)=3*a k/2 := by
  simp only [p,inner_add_left,inner_smul_left,EuclideanSpace.inner_single_left,
    conj_trivial,optimum_some,if_true,Fin.reduceEq,if_false,mul_zero,add_zero,
    prefixOptimum_inner_optimum j.isLt.le]
  rw [← mul_assoc,height_times_power,one_mul]
  ring

/-- The exact separating certificate on all reference vertices. -/
theorem vertex_inner_optimum (k : ℕ) (i : Coord k) :
    a k ≤ inner ℝ (vertices k i) (optimum k) := by
  rcases i with _ | ⟨j,t⟩
  · rw [vertices_none,base_inner_optimum]
  · fin_cases t
    · change a k ≤ inner ℝ (p j) (optimum k)
      rw [p_inner_optimum]
      linarith [a_pos k]
    · change a k ≤ inner ℝ (r j) (optimum k)
      rw [r_inner_optimum]
    · change a k ≤ inner ℝ (s j) (optimum k)
      rw [s_inner_optimum]

/-- The printed positive support O_k: base and every r/s pair, excluding every p. -/
def terminalIndices (k : ℕ) : Finset (Coord k) := by
  classical
  exact Finset.univ.filter (fun i => match i with | none => True | some (_,t) => t≠0)

def terminalWeight (k : ℕ) : Coord k → ℝ
  | none => a k
  | some (j,t) => if t=0 then 0 else a k*(64:ℝ)^(j.val+1)/2

theorem terminalWeight_nonneg (k : ℕ) (i : Coord k) : 0≤terminalWeight k i := by
  rcases i with _ | ⟨j,t⟩
  · exact (a_pos k).le
  · dsimp [terminalWeight]
    have ha := a_pos k
    split_ifs <;> positivity

theorem terminalWeight_pos_iff (k : ℕ) (i : Coord k) :
    0<terminalWeight k i ↔ i∈terminalIndices k := by
  rcases i with _ | ⟨j,t⟩
  · simp [terminalWeight,terminalIndices,a_pos]
  · by_cases ht : t=0 <;> simp [terminalWeight,terminalIndices,ht,a_pos]

theorem terminalWeight_sum (k : ℕ) : ∑ i,terminalWeight k i=1 := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,terminalWeight,
    if_true,Fin.reduceEq,if_false,zero_add]
  have he (j : Fin k) : a k*(64:ℝ)^(j.val+1)/2+a k*(64:ℝ)^(j.val+1)/2 =
      a k*(64:ℝ)^(j.val+1) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := a_mul_mass k
  rw [mass_eq_one_add_sum,mul_add,mul_one] at h
  exact h

theorem terminalWeight_combination (k : ℕ) :
    ∑ i,terminalWeight k i • vertices k i=optimum k := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,terminalWeight,
    if_true,Fin.reduceEq,if_false,vertices_none,vertices_p,vertices_r,vertices_s,
    zero_smul,zero_add]
  have hpair (j : Fin k) :
      (a k*(64:ℝ)^(j.val+1)/2) • r j + (a k*(64:ℝ)^(j.val+1)/2) • s j =
      EuclideanSpace.single (some (j,0)) ((8:ℝ)^(j.val+1)*a k) := by
    ext i
    simp only [r,s,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
    have he : a k*(64:ℝ)^(j.val+1)*height (j.val+1) = (8:ℝ)^(j.val+1)*a k := by
      rw [height,← square_power_eight]
      field_simp
    split_ifs <;> nlinarith only [he]
  simp_rw [hpair]
  ext i
  rcases i with _ | ⟨j,t⟩
  · simp [base]
  · by_cases ht : t=0 <;> simp [base,optimum_some,Pi.single_apply,ht,eq_comm]

theorem optimum_mem_convexHull (k : ℕ) : optimum k ∈ convexHull ℝ (Set.range (vertices k)) :=
  mem_convexHull_of_exists_fintype (terminalWeight k) (vertices k)
    (terminalWeight_nonneg k) (terminalWeight_sum k) (fun i => Set.mem_range_self i)
    (terminalWeight_combination k)

/-- The actual unique convex-hull optimum, certified independently of any run. -/
theorem optimum_minimum (k : ℕ) :
    (∀ v∈convexHull ℝ (Set.range (vertices k)), ‖optimum k‖≤‖v‖) ∧
    (∀ v∈convexHull ℝ (Set.range (vertices k)), ‖v‖≤‖optimum k‖ → v=optimum k) := by
  have hcert : ∀ v∈Set.range (vertices k), ‖optimum k‖^2≤ inner ℝ v (optimum k) := by
    rintro v ⟨i,rfl⟩
    rw [optimum_norm_sq]
    exact vertex_inner_optimum k i
  constructor
  · intro v hv
    have h := norm_sq_add_distance_le (history_inner_ge hcert v hv)
    nlinarith [sq_nonneg ‖v-optimum k‖,norm_nonneg v,norm_nonneg (optimum k)]
  · exact fun v hv hn => eq_of_history_and_norm_le hcert hv hn

/-- The printed coefficients are the unique barycentric representation of
 the optimum in the full reference family. -/
theorem terminalWeight_unique (k : ℕ) {w : Coord k → ℝ}
    (hs : ∑ i,w i=1) (hw : ∑ i,w i • vertices k i=optimum k) :
    w=terminalWeight k := by
  funext i
  exact (vertices_linearIndependent k).affineIndependent.eq_of_sum_eq_sum
    (hs.trans (terminalWeight_sum k).symm)
    (hw.trans (terminalWeight_combination k).symm) i (Finset.mem_univ i)

end
end SPLP.Simplex

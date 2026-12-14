/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSDescent
import SPLP.AffineProjectionExistence

namespace SPLP
noncomputable section
variable {κ : Type} [DecidableEq κ]

omit [DecidableEq κ] in
/-- A feasible warm point and a nonpositive projection always admit the
actual maximal ratio step followed by an allowed nonempty zero deletion. -/
theorem maximal_step_deletion_exists (A : Finset κ) (w z : κ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hz : ∃ i ∈ A, z i ≤ 0) :
    ∃ θ D, MaximalFeasibleStep A w z θ ∧ AllowedDeletion A (mixWeights w z θ) D := by
  classical
  let T : Finset ℝ := insert 1 ((A.filter (fun i => z i < w i)).image (fun i => w i/(w i-z i)))
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let θ := T.min' hT
  have hθmem : θ ∈ T := Finset.min'_mem _ _
  have hθle : ∀ t ∈ T, θ ≤ t := fun t ht => Finset.min'_le T t ht
  have hθ0 : 0 ≤ θ := by
    apply Finset.le_min'
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hiA,hiz⟩ := Finset.mem_filter.mp hi
      exact div_nonneg (hw i hiA) (sub_pos.mpr hiz).le
  have hθ1 : θ ≤ 1 := hθle 1 (Finset.mem_insert_self _ _)
  have hfeas : ∀ i ∈ A, 0 ≤ mixWeights w z θ i := by
    intro i hi
    by_cases hiz : z i < w i
    · have hr := hθle (w i/(w i-z i)) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hiz⟩,rfl⟩))
      have hh := (le_div_iff₀ (sub_pos.mpr hiz)).mp hr
      unfold mixWeights
      nlinarith
    · have hh := mul_nonneg hθ0 (sub_nonneg.mpr (le_of_not_gt hiz))
      have hh' := hw i hi
      unfold mixWeights
      nlinarith
  have hmax : MaximalFeasibleStep A w z θ := by
    refine ⟨hθ0,hθ1,hfeas,?_⟩
    intro t _ ht1 hf
    apply Finset.le_min'
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ht1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hiA,hiz⟩ := Finset.mem_filter.mp hi
      apply (le_div_iff₀ (sub_pos.mpr hiz)).mpr
      have hh := hf i hiA
      unfold mixWeights at hh
      nlinarith
  have hzero : ∃ i ∈ A, mixWeights w z θ i = 0 := by
    rcases Finset.mem_insert.mp hθmem with h1 | hm
    · obtain ⟨i,hi,hzi⟩ := hz
      refine ⟨i,hi,?_⟩
      have hn := hfeas i hi
      simp only [h1,mixWeights,sub_self,zero_mul,one_mul,zero_add] at hn ⊢
      exact le_antisymm hzi hn
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
      obtain ⟨hiA,hiz⟩ := Finset.mem_filter.mp hi
      refine ⟨i,hiA,?_⟩
      have hd : w i-z i ≠ 0 := (sub_pos.mpr hiz).ne'
      rw [← he]
      unfold mixWeights
      field_simp
      ring
  let D := A.filter (fun i => mixWeights w z θ i = 0)
  refine ⟨θ,D,hmax,?_,Finset.Subset.refl D,Or.inr rfl⟩
  obtain ⟨i,hi,hzi⟩ := hzero
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hzi⟩⟩

variable {ι : Type} [Fintype ι]

/-- Unconstrained least-squares projections exist on every finite support,
including the empty support; no independence assumption is needed. -/
theorem leastSquaresProjectionOn_exists (p : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    (A : Finset κ) : ∃ z, LeastSquaresProjectionOn p b A z := by
  obtain ⟨Z,hZ⟩ := affineProjectionOn_exists (Anchor.vertices p b 1) (Anchor.support A)
    ⟨none,Anchor.none_mem A⟩
  exact ⟨fun i => 1*Z (some i),Anchor.projection_pullback (by norm_num) hZ⟩

/-- The actual correction loop cannot get stuck. A legal execution exists
from every feasible warm vector, using the permitted all-zero deletion. -/
theorem nnls_correction_exists (p : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    (A : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i) :
    ∃ B u path, CorrectionPath (LeastSquaresProjectionOn p b) A w B u path := by
  generalize he : A.card = n
  induction n using Nat.strong_induction_on generalizing A w with
  | h n ih =>
    obtain ⟨z,hz⟩ := leastSquaresProjectionOn_exists p b A
    by_cases hpos : ∀ i ∈ A, 0 < z i
    · exact ⟨A,z,[A],CorrectionPath.accept hz hpos⟩
    · have hbad : ∃ i ∈ A, z i ≤ 0 := by push Not at hpos; exact hpos
      obtain ⟨θ,D,hθ,hD⟩ := maximal_step_deletion_exists A w z hw hbad
      obtain ⟨B,u,path,hnext⟩ := ih (A \ D).card (by rw [← he]; exact hD.card_drop)
        (A \ D) (mixWeights w z θ) (fun i hi => hθ.2.2.1 i (Finset.sdiff_subset hi)) rfl
      exact ⟨B,u,A::path,CorrectionPath.delete hz hbad hθ hD hnext⟩

/-- A nonterminal stable NNLS state always has a genuine next major cycle. -/
theorem nnls_major_exists [Fintype κ] (p : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    (A : Finset κ) (w : κ → ℝ) (hw : LeastSquaresProjectionOn p b A w)
    (hpos : ∀ i ∈ A, 0 < w i) (hstop : ¬ ∀ i, 0 ≤ nnlsGradient p b A w i) :
    ∃ B u path, NNLSMajorStep p b A w B u path := by
  have hneg : ∃ j, nnlsGradient p b A w j < 0 := by push Not at hstop; exact hstop
  obtain ⟨j,hj⟩ := hneg
  haveI : Nonempty κ := ⟨j⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (nnlsGradient p b A w) Finset.univ_nonempty
  have hiNeg := (hmin j (Finset.mem_univ _)).trans_lt hj
  have hi : i ∉ A := by
    intro hi
    have hn := Anchor.normal_on hw i hi
    change nnlsGradient p b A w i = 0 at hn
    rw [hn] at hiNeg
    exact (lt_irrefl _ hiNeg)
  have hfeas : ∀ j ∈ insert i A, 0 ≤ Function.update w i 0 j := by
    intro j hj
    by_cases he : j=i
    · subst j; simp
    · rw [Function.update_of_ne he]
      exact (hpos j ((Finset.mem_insert.mp hj).resolve_left he)).le
  obtain ⟨B,u,path,hcorr⟩ := nnls_correction_exists p b (insert i A) (Function.update w i 0) hfeas
  exact ⟨B,u,path,i,hi,hiNeg,fun j => hmin j (Finset.mem_univ _),hcorr⟩

end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Positive barycentric coefficients with equal vertex products certify
 the actual affine minimum and its uniqueness. -/
theorem corral_of_positive_stationarity (p : ι → E) (hp : AffineIndependent ℝ p)
    (w : ι → ℝ) (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1)
    (t : ℝ) (hn : ∀ i, inner ℝ (p i) (∑ j, w j • p j) = t) :
    IsCorralAt (Set.range p) (∑ j, w j • p j) := by
  let y := ∑ j, w j • p j
  have hy : y ∈ affineSpan ℝ (Set.range p) := by
    simpa only [weightedPoint,maintainedSet,Finset.coe_univ,Set.image_univ] using
      (weightedPoint_mem_affineSpan (p := p) (A := Finset.univ) hs)
  have ht : ‖y‖^2 = t := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; dsimp [y]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    change (∑ x, w x*inner ℝ (p x) (∑ j,w j • p j))=t
    simp only [hn,← Finset.sum_mul,hs,one_mul]
  have hinner : ∀ v ∈ affineSpan ℝ (Set.range p), inner ℝ v y=‖y‖^2 := by
    intro v hv
    apply affineSpan_induction (p := fun v => inner ℝ v y=‖y‖^2) hv
    · rintro v ⟨i,rfl⟩
      exact (hn i).trans ht.symm
    · intro a v x z hv hx hz
      simp only [vsub_eq_sub,vadd_eq_add,inner_add_left,inner_smul_left,inner_sub_left,
        hv,hx,hz,sub_self,mul_zero,zero_add]
  refine ⟨ι,inferInstance,p,w,rfl,hp,hw,hs,rfl,hy,?_,?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (hinner v hv).ge
    nlinarith [sq_nonneg ‖v-y‖,norm_nonneg v,norm_nonneg y]
  · intro v hv hle
    have h := norm_sq_add_distance_le (hinner v hv).ge
    have he : ‖v-y‖=0 := by nlinarith [norm_nonneg (v-y),norm_nonneg v,norm_nonneg y]
    exact sub_eq_zero.mp (norm_eq_zero.mp he)

omit [Fintype ι] [DecidableEq ι] in
/-- A positive solution of the unnormalized Gram row equations yields a corral. -/
theorem corral_of_positive_raw (p : ι → E) (hp : AffineIndependent ℝ p)
    (U : Finset ι) (hU : U.Nonempty) (w : ι → ℝ) (hw : ∀ i∈U,0<w i)
    (hn : ∀ i∈U, ∑ j∈U, w j * inner ℝ (p j) (p i) = 1) :
    ∃ y, IsCorralAt (p '' (↑U : Set ι)) y := by
  let Z := ∑ i∈U, w i
  have hZ : 0<Z := Finset.sum_pos hw hU
  let pU : U → E := fun i => p i.val
  let a : U → ℝ := fun i => w i.val/Z
  have ha : ∀ i,0<a i := fun i => div_pos (hw i.val i.property) hZ
  have hs : ∑ i, a i=1 := by
    simp only [a,← Finset.sum_div,Finset.sum_coe_sort]
    exact div_self hZ.ne'
  have hnormal (i : U) : inner ℝ (pU i) (∑ j, a j • pU j) = Z⁻¹ := by
    rw [inner_sum]
    simp only [inner_smul_right,pU,a]
    simp_rw [real_inner_comm (p _) (p i.val)]
    rw [Finset.sum_coe_sort U (fun j => w j/Z*inner ℝ (p j) (p i.val))]
    calc
      _ = (∑ j∈U,w j*inner ℝ (p j) (p i.val))/Z := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = Z⁻¹ := by rw [hn i.val i.property,one_div]
  have h := corral_of_positive_stationarity pU (hp.subtype _) a ha hs _ hnormal
  refine ⟨∑ j, a j • pU j,?_⟩
  have hr : Set.range pU = p '' (↑U : Set ι) := by
    ext v
    simp [pU]
  rwa [hr] at h

/-- Raw coefficients for an orthogonal family of singleton or paired blocks. -/
def pairedRaw (p : ι → E) (mate : ι → ι) (U : Finset ι) (i : ι) : ℝ :=
  (inner ℝ (p i) (p i) + if mate i ≠ i ∧ mate i ∈ U
    then inner ℝ (p i) (p (mate i)) else 0)⁻¹

omit [Fintype ι] in
/-- Every nonempty subset of an independent family of equal-norm pairs in
 mutually orthogonal blocks is a corral, provided each pair sum has positive
 squared norm. Fixed points of mate represent singleton blocks. -/
theorem paired_subset_corral (p : ι → E) (hp : AffineIndependent ℝ p)
    (mate : ι → ι) (hmate : Function.Involutive mate)
    (hdiag : ∀ i, inner ℝ (p (mate i)) (p (mate i)) = inner ℝ (p i) (p i))
    (hpos : ∀ i,0 < inner ℝ (p i) (p i))
    (hpair : ∀ i, mate i≠i → 0 < inner ℝ (p i) (p i)+inner ℝ (p i) (p (mate i)))
    (horth : ∀ i j, j≠i → j≠mate i → inner ℝ (p i) (p j)=0)
    (U : Finset ι) (hU : U.Nonempty) :
    ∃ y, IsCorralAt (p '' (↑U : Set ι)) y := by
  apply corral_of_positive_raw p hp U hU (pairedRaw p mate U)
  · intro i hi
    unfold pairedRaw
    split_ifs with h
    · exact inv_pos.mpr (hpair i h.1)
    · simpa using inv_pos.mpr (hpos i)
  · intro i hi
    by_cases hm : mate i≠i ∧ mate i∈U
    · have hw : pairedRaw p mate U (mate i) = pairedRaw p mate U i := by
        simp only [pairedRaw,hmate i,hdiag,if_pos hm,
          if_pos (show i≠mate i ∧ i∈U from ⟨hm.1.symm,hi⟩),real_inner_comm (p i) (p (mate i))]
      have hmi : mate i∈U.erase i := Finset.mem_erase.mpr ⟨hm.1,hm.2⟩
      rw [← Finset.sum_erase_add U _ hi,← Finset.sum_erase_add (U.erase i) _ hmi]
      have hz : (∑ j∈(U.erase i).erase (mate i), pairedRaw p mate U j * inner ℝ (p j) (p i))=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have h₁ := (Finset.mem_erase.mp hj).1
        have h₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [real_inner_comm,horth i j h₂ h₁,mul_zero]
      rw [hz,zero_add,hw,real_inner_comm (p i) (p (mate i)),← mul_add]
      rw [pairedRaw,if_pos hm]
      rw [add_comm (inner ℝ (p i) (p (mate i)))]
      exact inv_mul_cancel₀ (hpair i hm.1).ne'
    · rw [Finset.sum_eq_single i]
      · rw [pairedRaw,if_neg hm,add_zero]
        exact inv_mul_cancel₀ (hpos i).ne'
      · intro j hj hji
        have hjm : j≠mate i := by
          intro he
          subst j
          exact hm ⟨hji,hj⟩
        rw [real_inner_comm,horth i j hji hjm,mul_zero]
      · exact fun h => (h hi).elim

end
end SPLP

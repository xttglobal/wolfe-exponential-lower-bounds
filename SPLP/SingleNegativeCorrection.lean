/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionPathCongruence

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

def singleNegativeRatio (w z : ι → ℝ) (a : ι) : ℝ := w a/(w a-z a)

omit [DecidableEq ι] in
theorem singleNegativeRatio_bounds {w z : ι → ℝ} {a : ι} (hw : 0<w a) (hz : z a<0) :
    0<singleNegativeRatio w z a ∧ singleNegativeRatio w z a<1 := by
  have hd : 0<w a-z a := by linarith
  exact ⟨div_pos hw hd,(div_lt_one hd).mpr (by linarith)⟩

omit [DecidableEq ι] in
theorem singleNegativeRatio_zero {w z : ι → ℝ} {a : ι} (hw : 0<w a) (hz : z a<0) :
    mixWeights w z (singleNegativeRatio w z a) a=0 := by
  have hd : w a-z a≠0 := by linarith
  dsimp only [mixWeights,singleNegativeRatio]
  field_simp
  ring

omit [DecidableEq ι] in
theorem singleNegativeRatio_other_pos {w z : ι → ℝ} {a i : ι} (hw : 0<w a) (hz : z a<0)
    (hwi : 0≤w i) (hzi : 0<z i) : 0<mixWeights w z (singleNegativeRatio w z a) i := by
  have ht := singleNegativeRatio_bounds hw hz
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr ht.2).le hwi) (mul_pos ht.1 hzi)

theorem singleNegativeRatio_step {A : Finset ι} {w z : ι → ℝ} {a : ι} (ha : a∈A)
    (hw : 0<w a) (hz : z a<0) (hwn : ∀ i∈A,0≤w i) (hzp : ∀ i∈A,i≠a → 0<z i) :
    MaximalFeasibleStep A w z (singleNegativeRatio w z a) := by
  have ht := singleNegativeRatio_bounds hw hz
  refine ⟨ht.1.le,ht.2.le,?_,?_⟩
  · intro i hi
    by_cases he : i=a
    · subst i; rw [singleNegativeRatio_zero hw hz]
    · exact (singleNegativeRatio_other_pos hw hz (hwn i hi) (hzp i hi he)).le
  · intro t _ _ hf
    have h := hf a ha
    dsimp only [mixWeights] at h
    apply (le_div_iff₀ (by linarith : 0<w a-z a)).mpr
    nlinarith

/-- Exactly one negative projected coefficient, with positive old mass
there, forces its sole deletion and then acceptance of a surviving corral. -/
theorem single_negative_correction {p : ι → E} (hp : AffineIndependent ℝ p)
    {A : Finset ι} {w z : ι → ℝ} {a : ι} {y : E} (ha : a∈A)
    (hw : 0<w a) (hz : z a<0) (hwn : ∀ i∈A,0≤w i) (hzp : ∀ i∈A,i≠a → 0<z i)
    (hproj : AffineProjectionOn p A z)
    (hunique : ∀ Z, AffineProjectionOn p A Z → ∀ i∈A,Z i=z i)
    (hcorral : IsCorralAt (maintainedSet p (A\{a})) y) :
    (∃ u, MinorCorrection p A w (A\{a}) u 2 ∧ weightedPoint p (A\{a}) u=y) ∧
    (∀ B u n, MinorCorrection p A w B u n → B=A\{a} ∧ n=2 ∧ weightedPoint p B u=y) := by
  let θ := singleNegativeRatio w z a
  have hstep := singleNegativeRatio_step ha hw hz hwn hzp
  have hzero (i : ι) (hi : i∈A) : mixWeights w z θ i=0 ↔ i=a := by
    constructor
    · intro hi0
      by_contra hne
      exact (ne_of_gt (singleNegativeRatio_other_pos hw hz (hwn i hi) (hzp i hi hne))) hi0
    · rintro rfl
      exact singleNegativeRatio_zero hw hz
  have hdel : AllowedDeletion A (mixWeights w z θ) {a} := by
    refine ⟨Finset.singleton_nonempty _,?_,Or.inl (Finset.card_singleton _)⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact Finset.mem_filter.mpr ⟨ha,singleNegativeRatio_zero hw hz⟩
  have htail := minorCorrection_at_corral hp hcorral (mixWeights w z θ)
  constructor
  · obtain ⟨u,hu,hpoint⟩ := htail.1
    exact ⟨u,.delete hproj ⟨a,ha,hz.le⟩ hstep hdel hu,hpoint⟩
  · intro B u n run
    cases run with
    | accept hZ hpos =>
      have he := hunique _ hZ a ha
      have h := hpos a ha
      rw [he] at h
      exact (not_lt_of_ge hz.le h).elim
    | @delete A w Z t D B u n hZ _ ht hD next =>
      have he := hunique Z hZ
      have ht' : MaximalFeasibleStep A w z t := ht.congr (fun _ _ => rfl) (fun i hi => (he i hi).symm)
      have hte : t=θ := ht'.unique hstep (fun _ _ => rfl)
      subst t
      have hmix (i : ι) (hi : i∈A) : mixWeights w z θ i=mixWeights w Z θ i := by
        simp only [mixWeights,he i hi]
      have hd := hD.congr hmix
      have hDa := hd.unique_zero hzero
      subst D
      obtain ⟨path,hlen,hpath⟩ := next.exists_path
      have hn : MinorCorrection p (A\{a}) (mixWeights w z θ) B u n := by
        rw [← hlen]
        exact (hpath.warm_congr (mixWeights w z θ) (fun i hi => hmix i (Finset.sdiff_subset hi))).to_minor
      obtain ⟨hB,hn',hpoint⟩ := htail.2 B u n hn
      exact ⟨hB,by omega,hpoint⟩

end
end SPLP

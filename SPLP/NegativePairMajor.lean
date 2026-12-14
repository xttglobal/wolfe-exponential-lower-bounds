/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NegativePairCorral

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A negative entering pair produces a genuine first major cycle, with
one projection and no boundary deletions. -/
theorem negative_pair_major_exists {o : E → E} {x y : E}
    (ho : o x=y) (hneg : inner ℝ x y<0) :
    WolfeMajorCycle o {x} x {x,y} (NegativePair.point x y) 1 := by
  let p := NegativePair.family x y
  have hp : AffineIndependent ℝ p := affineIndependent_of_ne ℝ (NegativePair.ne hneg)
  have hc : IsCorralAt (maintainedSet p Finset.univ) (NegativePair.point x y) := by
    rw [maintainedSet_univ,NegativePair.family_range]
    exact NegativePair.corral hneg
  obtain ⟨u,hu,hs,hpoint,hproj,_⟩ := hc.reindex hp.injective
  refine ⟨?_,Fin 2,inferInstance,inferInstance,p,![1,0],Finset.univ,u,?_,hp,?_,?_,?_,?_,?_,
    .accept hproj hu,?_,hpoint⟩
  · rw [ho,real_inner_comm x y]
    exact hneg.trans_le (sq_nonneg ‖x‖)
  · rw [NegativePair.family_range,ho,Set.pair_comm]
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · simp [weightedPoint,p,NegativePair.family,Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · have hh : x=y := by simpa [p,NegativePair.family,ho] using hi
      exact ((NegativePair.ne hneg) hh).elim
    · rfl
  · intro i hi
    fin_cases i
    · norm_num
    · exact (hi (by simp [p,NegativePair.family,ho])).elim
  · rw [maintainedSet_univ,NegativePair.family_range]

/-- Every realization of that major cycle has the same pair, point and
one projection; the algorithm's internal labels and warm coefficients
are not fixed by this theorem's hypotheses. -/
theorem negative_pair_major_unique {o : E → E} {x y z : E} {C : Set E} {n : ℕ}
    (ho : o x=y) (hneg : inner ℝ x y<0) (run : WolfeMajorCycle o {x} x C z n) :
    C={x,y} ∧ z=NegativePair.point x y ∧ n=1 := by
  obtain ⟨_,κ,hκ,hdec,p,w,B,u,hr,hp,_,_,_,_,_,hminor,hB,hz⟩ := run
  have hc : IsCorralAt (maintainedSet p Finset.univ) (NegativePair.point x y) := by
    rw [maintainedSet_univ,hr,ho,Set.pair_comm]
    exact NegativePair.corral hneg
  obtain ⟨hBU,hn,hpoint⟩ := (minorCorrection_at_corral hp hc w).2 B u n hminor
  refine ⟨?_,hz.symm.trans hpoint,hn⟩
  rw [← hB,hBU,maintainedSet_univ,hr,ho,Set.pair_comm]

end
end SPLP

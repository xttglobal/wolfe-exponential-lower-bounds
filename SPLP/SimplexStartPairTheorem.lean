/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAcquisitionRetention

namespace SPLP.Simplex
noncomputable section

theorem wolfe_level_run_at_least_acquisition (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j t) N) : startAcquisitionCycles t≤N := by
  by_cases ht : t=0
  · subst t; exact wolfe_p_run_at_least_three k j ho run
  · simpa only [startAcquisitionCycles,if_neg ht] using wolfe_rs_run_at_least_two k j t ht ho run

/-- Every actual prefix before acquisition admits its next major cycle;
existence does not rely on selecting an unrelated favorable execution. -/
theorem wolfe_level_before_acquisition_next (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : N<startAcquisitionCycles t) :
    ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n := by
  have hbound : N<3 := by unfold startAcquisitionCycles at hN;split_ifs at hN <;> omega
  have hcases : N=0 ∨ N=1 ∨ N=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [run.initial_corral,run.initial]
    exact ⟨_,_,_,wolfe_first_pair_exists k j t ho⟩
  · by_cases ht : t=0
    · subst t
      obtain ⟨hC,hy,_⟩ := wolfe_level_prefix_first k j 0 ho run (by decide)
      rw [hC,hy]
      by_cases hj : j.val=0
      · exact ⟨_,_,_,wolfe_p_first_level_second_exists k j hj ho⟩
      · exact ⟨_,_,_,wolfe_ps_anchor_exists k j (by omega) ho⟩
    · obtain ⟨hC,hy,_⟩ := wolfe_rs_prefix_first k j t ht ho run (by decide)
      rw [hC,hy]
      exact ⟨_,_,_,wolfe_pair_anchor_exists k j ho⟩
  · have ht : t=0 := by
      by_contra ht
      simp [startAcquisitionCycles,ht] at hN
    subst t
    by_cases hj : j.val=0
    · obtain ⟨hC,hy,_,_⟩ := wolfe_p_first_level_prefix_two k j hj ho run (by decide)
      rw [hC,hy]
      exact ⟨_,_,_,wolfe_pair_anchor_exists k j ho⟩
    · obtain ⟨hC,hy,_,_⟩ := wolfe_p_later_prefix_two k j (by omega) ho run (by decide)
      rw [hC,hy]
      exact ⟨_,_,_,wolfe_start_ps_major_exists k j ho⟩

/-- The start-pair lemma: every r/s start acquires its anchored pair
in exactly two cycles, every p start in exactly three, and the anchor is
retained thereafter. Prefixes use arbitrary legal corrections and either
zero-deletion convention; no terminal execution is assumed. The companion
minor-path theorem includes every intermediate support after acquisition. -/
theorem wolfe_start_pair (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j t) (startAcquisitionCycles t)) ∧
    (∀ N (run : WolfePrefix o (startVertex k j t) N),startAcquisitionCycles t≤N →
      run.corral (startAcquisitionCycles t)={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point (startAcquisitionCycles t)=startPairAnchorPoint k j ∧
      (∀ m<startAcquisitionCycles t,run.corral m≠{wolfeVertices k none,startVertex k j 1,startVertex k j 2}) ∧
      (∀ m,startAcquisitionCycles t≤m → m≤N → wolfeVertices k none∈run.corral m)) ∧
    (∀ N (run : WolfePrefix o (startVertex k j t) N),N<startAcquisitionCycles t →
      ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n) ∧
    (∀ N (_run : WolfeRun o (startVertex k j t) N),startAcquisitionCycles t≤N) := by
  refine ⟨wolfe_level_acquisition_exists k j t ho,?_,?_,?_⟩
  · intro N run hN
    have h := wolfe_level_acquisition k j t ho run hN
    exact ⟨h.1,h.2,wolfe_level_pair_first_time k j t ho run hN,
      fun m hm hmn => wolfe_level_anchor_retained k j t ho run m hm hmn⟩
  · exact fun N run hN => wolfe_level_before_acquisition_next k j t ho run hN
  · exact fun N run => wolfe_level_run_at_least_acquisition k j t ho run

end
end SPLP.Simplex

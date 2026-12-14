/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexBaseStart

namespace SPLP.Simplex
noncomputable section

/-- Strict entering choice at the unanchored r/s segment. -/
theorem wolfe_pair_midpoint_unique (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    ∃ i : Option (Coord k),o (pairMidpoint k j)=wolfeVertices k i ∧
      inner ℝ (o (pairMidpoint k j)) (pairMidpoint k j)<‖pairMidpoint k j‖^2 ∧
      ∀ l : Option (Coord k),l≠i →
        inner ℝ (o (pairMidpoint k j)) (pairMidpoint k j)<
          inner ℝ (wolfeVertices k l) (pairMidpoint k j) := by
  obtain ⟨hc,hi⟩ := pair_midpoint_enters_anchor k j ho
  refine ⟨none,hc,hi,?_⟩
  intro l hl
  rw [hc]
  cases l with
  | none => exact (hl rfl).elim
  | some l => exact pair_midpoint_anchor_strict k j l

/-- All acquisition choices are globally strict, including the different
second-cycle branches of the first-level and higher-level p starts. -/
theorem wolfe_level_before_acquisition_unique (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : N<startAcquisitionCycles t) :
    ∃ i : Option (Coord k),o (run.point N)=wolfeVertices k i ∧
      inner ℝ (o (run.point N)) (run.point N)<‖run.point N‖^2 ∧
      ∀ l : Option (Coord k),l≠i →
        inner ℝ (o (run.point N)) (run.point N)< inner ℝ (wolfeVertices k l) (run.point N) := by
  have hbound : N<3 := by unfold startAcquisitionCycles at hN;split_ifs at hN <;> omega
  have hcases : N=0 ∨ N=1 ∨ N=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [run.initial]
    obtain ⟨hc,hi⟩ := wolfe_level_start_entering k j t ho
    refine ⟨some (some (j,startPartner t)),hc,hi,?_⟩
    rw [hc]
    exact start_global_unique k j t
  · by_cases ht : t=0
    · subst t
      rw [(wolfe_level_prefix_first k j 0 ho run (by decide)).2.1]
      obtain ⟨hc,hi⟩ := wolfe_p_start_second_entering k j ho
      refine ⟨startPSChoice k j,hc,hi,?_⟩
      rw [hc]
      exact start_ps_global_unique k j
    · rw [(wolfe_rs_prefix_first k j t ht ho run (by decide)).2.1]
      exact wolfe_pair_midpoint_unique k j ho
  · have ht : t=0 := by
      by_contra ht
      simp [startAcquisitionCycles,ht] at hN
    subst t
    by_cases hj : j.val=0
    · rw [(wolfe_p_first_level_prefix_two k j hj ho run (by decide)).2.1]
      exact wolfe_pair_midpoint_unique k j ho
    · rw [(wolfe_p_later_prefix_two k j (by omega) ho run (by decide)).2.1]
      have hc := wolfe_start_ps_next_r k j ho
      obtain ⟨hi,hs⟩ := wolfe_start_ps_strict k j
      refine ⟨some (some (j,1)),hc,?_,?_⟩
      · rw [hc];exact hi
      · rw [hc];exact hs

theorem wolfe_level_prefix_unique_entering (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : N<levelStartCount k j t) :
    ∃ i : Option (Coord k),o (run.point N)=wolfeVertices k i ∧
      inner ℝ (o (run.point N)) (run.point N)<‖run.point N‖^2 ∧
      ∀ l : Option (Coord k),l≠i →
        inner ℝ (o (run.point N)) (run.point N)< inner ℝ (wolfeVertices k l) (run.point N) := by
  by_cases ha : startAcquisitionCycles t≤N
  · obtain ⟨joined,hs,_⟩ := wolfe_level_prefix_splice k j t ho run ha
    have hm := canonicalPairTime_le_count k j
    have hshort : canonicalPairTime j.val+(N-startAcquisitionCycles t)<4*2^k-3 := by
      unfold levelStartCount at hN
      omega
    obtain ⟨i,hc,hi,hu⟩ := wolfe_prefix_unique_entering k ho joined hshort
    rw [(hs N ha le_rfl).1] at hc hi hu
    exact ⟨some i,hc,hi,hu⟩
  · exact wolfe_level_before_acquisition_unique k j t ho run (by omega)

theorem wolfe_base_prefix_unique_entering (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some none)) N) (hN : N<4*2^k-3) :
    ∃ i : Option (Coord k),o (run.point N)=wolfeVertices k i ∧
      inner ℝ (o (run.point N)) (run.point N)<‖run.point N‖^2 ∧
      ∀ l : Option (Coord k),l≠i →
        inner ℝ (o (run.point N)) (run.point N)< inner ℝ (wolfeVertices k l) (run.point N) := by
  by_cases hp : 0<N
  · obtain ⟨joined,hs⟩ := wolfe_base_prefix_splice k ho run hp
    obtain ⟨i,hc,hi,hu⟩ := wolfe_prefix_unique_entering k ho joined (by omega)
    rw [(hs N hp le_rfl).1] at hc hi hu
    exact ⟨some i,hc,hi,hu⟩
  · have he : N=0 := by omega
    subst N
    rw [run.initial]
    have hc := wolfe_base_start_enters_anchor k ho
    refine ⟨none,hc,(wolfe_base_first_pair k ho).1,?_⟩
    rw [hc]
    exact wolfe_base_start_strict k

end
end SPLP.Simplex

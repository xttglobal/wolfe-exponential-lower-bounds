/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPairPosition
import SPLP.WolfePrefixOperations

namespace SPLP.Simplex
noncomputable section

/-- Acquisition followed by the exact remaining canonical suffix. -/
def levelStartCount (k : ℕ) (j : Fin k) (t : Fin 3) : ℕ :=
  startAcquisitionCycles t+(4*2^k-3-canonicalPairTime j.val)

theorem startAcquisitionCycles_pos (t : Fin 3) : 0<startAcquisitionCycles t := by
  unfold startAcquisitionCycles
  split_ifs <;> omega

/-- An arbitrary post-acquisition execution is a suffix of a legal
anchor-start execution; no assumption of eventual termination is used. -/
theorem wolfe_level_prefix_splice (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (ha : startAcquisitionCycles t≤N) :
    ∃ joined : WolfePrefix o (wolfeVertices k none)
        (canonicalPairTime j.val+(N-startAcquisitionCycles t)),
      (∀ m,startAcquisitionCycles t≤m → m≤N →
        joined.point (canonicalPairTime j.val+(m-startAcquisitionCycles t))=run.point m ∧
        joined.corral (canonicalPairTime j.val+(m-startAcquisitionCycles t))=run.corral m) ∧
      (∀ m,startAcquisitionCycles t≤m → m<N →
        joined.minorCount (canonicalPairTime j.val+(m-startAcquisitionCycles t))=run.minorCount m) := by
  obtain ⟨canonical⟩ := wolfe_count_exists k ho
  have hc := wolfe_run_at_pair k j ho canonical
  have hr := wolfe_level_acquisition k j t ho run ha
  exact (canonical.toPrefix.truncate _ (canonicalPairTime_le_count k j)).splice_after run
    (canonicalPairTime_pos j.val) ha (hc.2.trans hr.2.symm) (hc.1.trans hr.1.symm)

/-- Complete executions exist from every level vertex, by attaching the
canonical terminal suffix to an actual acquisition prefix. -/
theorem wolfe_level_count_exists (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfeRun o (startVertex k j t) (levelStartCount k j t)) := by
  obtain ⟨canonical⟩ := wolfe_count_exists k ho
  obtain ⟨acquisition⟩ := wolfe_level_acquisition_exists k j t ho
  have hc := wolfe_run_at_pair k j ho canonical
  have hr := wolfe_level_acquisition k j t ho acquisition le_rfl
  obtain ⟨joined,_⟩ := acquisition.splice_complete canonical (startAcquisitionCycles_pos t)
    (canonicalPairTime_le_count k j) (hr.2.trans hc.2.symm) (hr.1.trans hc.1.symm)
  exact ⟨joined⟩

/-- Exact runtime for every finite executed prefix, including prefixes
which have not yet acquired the anchor. This also rules out early stalls
and unbounded legal executions. -/
theorem wolfe_level_execution_exact (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) :
    N≤levelStartCount k j t ∧
      ((‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N)) ↔ N=levelStartCount k j t) ∧
      (N<levelStartCount k j t → ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n) := by
  by_cases ha : startAcquisitionCycles t≤N
  · obtain ⟨joined,hs,_⟩ := wolfe_level_prefix_splice k j t ho run ha
    obtain ⟨hbound,hstop,hnext⟩ := wolfe_execution_exact k ho joined
    have hpoint := (hs N ha le_rfl).1
    have hcorral := (hs N ha le_rfl).2
    rw [hpoint] at hstop
    have hm := canonicalPairTime_le_count k j
    unfold levelStartCount
    refine ⟨by omega,?_,?_⟩
    · exact hstop.trans (by omega)
    · intro hN
      obtain ⟨C,y,n,hn⟩ := hnext (by omega)
      rw [hpoint,hcorral] at hn
      exact ⟨C,y,n,hn⟩
  · have hshort : N<startAcquisitionCycles t := by omega
    have hnext := wolfe_level_before_acquisition_next k j t ho run hshort
    have hstop : ¬ ‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N) := by
      obtain ⟨C,y,n,hn⟩ := hnext
      exact not_le_of_gt hn.1
    unfold levelStartCount
    exact ⟨by omega,by constructor;exact fun h => (hstop h).elim;omega,fun _ => hnext⟩

theorem wolfe_level_major_count (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j t) N) : N=levelStartCount k j t :=
  (wolfe_level_execution_exact k j t ho run.toPrefix).2.1.mp run.terminal

theorem levelStartCount_p (k : ℕ) (j : Fin k) :
    levelStartCount k j 0=4*2^k-2^(j.val+2) := by
  have h := canonicalPairTime_le_count k j
  have hm := canonicalPairTime_pos j.val
  have hp : 2^(j.val+2)=canonicalPairTime j.val := by
    simp [canonicalPairTime,pow_add,Nat.mul_comm]
  simp only [levelStartCount,startAcquisitionCycles,ite_true,hp]
  omega

theorem levelStartCount_rs (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0) :
    levelStartCount k j t=4*2^k-2^(j.val+2)-1 := by
  have h := canonicalPairTime_le_count k j
  have hm := canonicalPairTime_pos j.val
  have hp : 2^(j.val+2)=canonicalPairTime j.val := by
    simp [canonicalPairTime,pow_add,Nat.mul_comm]
  simp only [levelStartCount,startAcquisitionCycles,if_neg ht,hp]
  omega

end
end SPLP.Simplex

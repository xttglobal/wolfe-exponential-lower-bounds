/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPairAnchorMajor

namespace SPLP.Simplex
noncomputable section

/-- Both r/s initial orientations reach the same completed segment. -/
theorem wolfe_rs_first_exists (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {startVertex k j t} (startVertex k j t)
      {startVertex k j 1,startVertex k j 2} (pairMidpoint k j) 1 := by
  have h := wolfe_first_pair_exists k j t ho
  have hcase : t=1 ∨ t=2 := by omega
  rcases hcase with rfl | rfl
  · simpa only [show startPartner 1=2 from rfl,first_r_pair_point] using h
  · simpa only [show startPartner 2=1 from rfl,first_s_pair_point,Set.pair_comm] using h

theorem wolfe_rs_prefix_first (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : 0<N) :
    run.corral 1={startVertex k j 1,startVertex k j 2} ∧
      run.point 1=pairMidpoint k j ∧ run.minorCount 0=1 := by
  have h := wolfe_level_prefix_first k j t ho run hN
  have hcase : t=1 ∨ t=2 := by omega
  rcases hcase with rfl | rfl
  · simpa only [show startPartner 1=2 from rfl,first_r_pair_point] using h
  · simpa only [show startPartner 2=1 from rfl,first_s_pair_point,Set.pair_comm] using h

/-- A two-major-cycle prefix actually exists for every r/s start and every
valid oracle; this result does not assume an eventual completed run. -/
theorem wolfe_rs_two_cycle_exists (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j t) 2) := by
  refine ⟨{
    point := fun m => if m=0 then startVertex k j t else if m=1 then pairMidpoint k j else startPairAnchorPoint k j
    corral := fun m => if m=0 then {startVertex k j t} else if m=1 then {startVertex k j 1,startVertex k j 2}
      else {wolfeVertices k none,startVertex k j 1,startVertex k j 2}
    minorCount := fun _ => 1
    initial := by simp
    initial_corral := by simp
    step := ?_ }⟩
  intro m hm
  interval_cases m
  · simpa using wolfe_rs_first_exists k j t ht ho
  · simpa using wolfe_pair_anchor_exists k j ho

/-- Every executed prefix agrees after exactly two major cycles,
including both projection counts. -/
theorem wolfe_rs_prefix_two (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : 2≤N) :
    run.corral 2={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point 2=startPairAnchorPoint k j ∧ run.minorCount 0=1 ∧ run.minorCount 1=1 := by
  obtain ⟨hC,hy,hn⟩ := wolfe_rs_prefix_first k j t ht ho run (by omega)
  have h := run.step 1 (by omega)
  rw [hC,hy] at h
  obtain ⟨hC₂,hy₂,hn₂⟩ := wolfe_pair_anchor_unique k j ho h
  exact ⟨hC₂,hy₂,hn,hn₂⟩

/-- The anchor first belongs to a completed corral at index two;
the two-cycle acquisition assertion is exact, not just an upper bound. -/
theorem wolfe_rs_anchor_first_time (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : 2≤N) :
    wolfeVertices k none ∉ run.corral 0 ∧ wolfeVertices k none ∉ run.corral 1 ∧
      wolfeVertices k none ∈ run.corral 2 := by
  have hinj := (wolfeVertices_affineIndependent k).injective
  have hne (s : Fin 3) : wolfeVertices k none≠startVertex k j s := by
    intro h
    have he := hinj h
    cases he
  rw [run.initial_corral,(wolfe_rs_prefix_first k j t ht ho run (by omega)).1,
    (wolfe_rs_prefix_two k j t ht ho run hN).1]
  exact ⟨by simpa using hne t,by simp [hne],by simp⟩

/-- The actual stopping test prevents an r/s-start run from ending
before the two verified acquisition cycles. -/
theorem wolfe_rs_run_at_least_two (k : ℕ) (j : Fin k) (t : Fin 3) (ht : t≠0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j t) N) : 2≤N := by
  by_contra hN
  have hcases : N=0 ∨ N=1 := by omega
  rcases hcases with rfl | rfl
  · have hstop := run.terminal
    rw [run.initial] at hstop
    exact not_lt_of_ge hstop (wolfe_level_start_entering k j t ho).2
  · have hfirst := wolfe_rs_prefix_first k j t ht ho run.toPrefix (by omega)
    have hstop := run.terminal
    have hy : run.point 1=pairMidpoint k j := hfirst.2.1
    rw [hy] at hstop
    exact not_lt_of_ge hstop (pair_midpoint_enters_anchor k j ho).2

end
end SPLP.Simplex

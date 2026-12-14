/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexNNLSPrefix
import SPLP.SimplexWolfeUniqueness
import SPLP.AnchorMajorExistence

namespace SPLP.Simplex
noncomputable section

/-- The exact bound applies to every executed prefix, without a stopping
premise. In particular no infinite legal execution is hidden by the
completed-run quantifiers in the earlier count theorem. -/
theorem wolfe_prefix_length (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) : N ≤ 4*2^k-3 := by
  obtain ⟨S,W,P,hS,hW,hstep,_,_⟩ := anchor_prefix_pullback k horacle run
  have ht := nnls_trace_between (nnlsColumns k) Lift.target S W P N hstep 0 N (by omega)
  simp only [Nat.zero_add,hS,hW] at ht
  simpa only [nnlsSlice_length] using nnls_trace_prefix_length k ht

/-- The actual Wolfe stopping test holds if and only if an arbitrary
executed prefix has already reached the printed exponential count. -/
theorem wolfe_prefix_stopping_iff (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) :
    (‖run.point N‖^2 ≤ inner ℝ (oracle (run.point N)) (run.point N)) ↔ N = 4*2^k-3 := by
  obtain ⟨S,W,P,hS,hW,hstep,hs,_⟩ := anchor_prefix_pullback k horacle run
  have ht := nnls_trace_between (nnlsColumns k) Lift.target S W P N hstep 0 N (by omega)
  simp only [Nat.zero_add,hS,hW] at ht
  have hstop : (∀ i, 0 ≤ nnlsGradient (nnlsColumns k) Lift.target (S N) (W N) i) ↔ N = 4*2^k-3 := by
    simpa only [nnlsSlice_length] using nnls_prefix_stopping_iff k ht
  have hy := (hs N le_rfl).2.2.2
  have hp := (hs N le_rfl).1
  constructor
  · intro h
    apply hstop.mp
    apply (Anchor.stopping_iff hp (anchorRadius_pos k)).mp
    intro i
    have ho := (horacle (run.point N)).2 i
    rw [hy] at h ho
    exact h.trans ho
  · intro h
    have hgrad := hstop.mpr h
    obtain ⟨i,hi⟩ := (horacle (run.point N)).1
    rw [hy] at hi ⊢
    rw [← hi]
    exact (Anchor.stopping_iff hp (anchorRadius_pos k)).mpr hgrad i

/-- Every prefix shorter than the exact count has a genuine next cycle;
it cannot halt because a legal correction or entering choice is absent. -/
theorem wolfe_prefix_next_exists (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) (hN : N < 4*2^k-3) :
    ∃ C y n, WolfeMajorCycle oracle (run.corral N) (run.point N) C y n := by
  have hnonstop : ¬ ‖run.point N‖^2 ≤ inner ℝ (oracle (run.point N)) (run.point N) := by
    intro h
    exact (Nat.ne_of_lt hN) ((wolfe_prefix_stopping_iff k horacle run).mp h)
  obtain ⟨S,W,P,_,_,_,hs,_⟩ := anchor_prefix_pullback k horacle run
  have hstate := hs N le_rfl
  rw [hstate.2.2.1,hstate.2.2.2]
  apply Anchor.major_exists (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k)
    (anchorRadius_eq k) (anchor_projection_bound k) horacle hstate.1 hstate.2.1
  rw [← hstate.2.2.2]
  exact lt_of_not_ge hnonstop

/-- Full runtime assertion for arbitrary finite executions: no prefix
exceeds T, every shorter prefix can continue, and stopping is exactly at T.
This theorem does not assume that the input execution terminates. -/
theorem wolfe_execution_exact (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) :
    N ≤ 4*2^k-3 ∧
      ((‖run.point N‖^2 ≤ inner ℝ (oracle (run.point N)) (run.point N)) ↔ N = 4*2^k-3) ∧
      (N < 4*2^k-3 → ∃ C y n, WolfeMajorCycle oracle (run.corral N) (run.point N) C y n) :=
  ⟨wolfe_prefix_length k horacle run,wolfe_prefix_stopping_iff k horacle run,
    wolfe_prefix_next_exists k horacle run⟩

/-- Every executed prefix has the correct completed corral prefix. -/
theorem wolfe_prefix_corrals (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) :
    ∃ tail, (nnlsSupportList k).map (fun A => maintainedSet (wolfeVertices k) (Anchor.support A)) =
      nnlsSlice run.corral 1 N++tail := by
  obtain ⟨S,W,P,hS,hW,hstep,hs,_⟩ := anchor_prefix_pullback k horacle run
  have ht := nnls_trace_between (nnlsColumns k) Lift.target S W P N hstep 0 N (by omega)
  simp only [Nat.zero_add,hS,hW] at ht
  obtain ⟨tail,hlist⟩ := nnls_trace_prefix k ht
  refine ⟨tail.map (fun A => maintainedSet (wolfeVertices k) (Anchor.support A)),?_⟩
  rw [hlist,List.map_append,← nnlsSlice_map]
  congr 1
  apply nnlsSlice_congr
  intro m _ hm
  exact (hs m (by omega)).2.2.1.symm

/-- Strict uniqueness of the actual oracle vertex at the endpoint of
any nonterminal prefix, without assuming eventual termination. -/
theorem wolfe_prefix_unique_entering (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) (hN : N < 4*2^k-3) :
    ∃ i : Coord k, oracle (run.point N) = wolfeVertices k (some i) ∧
      inner ℝ (oracle (run.point N)) (run.point N) < ‖run.point N‖^2 ∧
      ∀ j : Option (Coord k), j ≠ some i →
        inner ℝ (oracle (run.point N)) (run.point N) < inner ℝ (wolfeVertices k j) (run.point N) := by
  obtain ⟨S,W,P,hS,hW,hstep,hs,_⟩ := anchor_prefix_pullback k horacle run
  have ht := nnls_trace_between (nnlsColumns k) Lift.target S W P N hstep 0 N (by omega)
  simp only [Nat.zero_add,hS,hW] at ht
  have hnonstop : ¬ ∀ i, 0 ≤ nnlsGradient (nnlsColumns k) Lift.target (S N) (W N) i := by
    intro h
    have hh := (nnls_prefix_stopping_iff k ht).mp h
    rw [nnlsSlice_length] at hh
    omega
  obtain ⟨i,hneg,hu⟩ := nnls_prefix_unique_entering k ht hnonstop
  have hw := (hs N le_rfl).1
  have hy := (hs N le_rfl).2.2.2
  have hchoice := Anchor.oracle_at_unique_gradient (anchorRadius_pos k) horacle hw i hneg hu
  have himp : inner ℝ (oracle (run.point N)) (run.point N) < ‖run.point N‖^2 := by
    apply lt_of_not_ge
    intro h
    exact (Nat.ne_of_lt hN) ((wolfe_prefix_stopping_iff k horacle run).mp h)
  refine ⟨i,by rw [hy]; exact hchoice,himp,?_⟩
  intro j hj
  rw [hy,hchoice]
  change inner ℝ (wolfeVertices k (some i)) _ < inner ℝ (wolfeVertices k j) _
  have hpi := Anchor.vertex_price hw (anchorRadius k) i
  change inner ℝ (wolfeVertices k (some i)) _ - _ = _ at hpi
  cases j with
  | none =>
    have ha := Anchor.anchor_price hw
    have hn := mul_neg_of_pos_of_neg (anchorRadius_pos k) hneg
    change _ < inner ℝ (-Lift.target) _
    linarith
  | some j =>
    have hji : j ≠ i := by intro he; subst j; exact hj rfl
    have hpj := Anchor.vertex_price hw (anchorRadius k) j
    change inner ℝ (wolfeVertices k (some j)) _ - _ = _ at hpj
    have hh := mul_lt_mul_of_pos_left (hu j hji) (anchorRadius_pos k)
    linarith

end
end SPLP.Simplex

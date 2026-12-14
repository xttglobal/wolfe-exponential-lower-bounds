/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAnchorRun

namespace SPLP
noncomputable section

theorem nnlsSlice_map {α β : Type} (f : ℕ → α) (g : α → β) (s n : ℕ) :
    nnlsSlice (g ∘ f) s n = (nnlsSlice f s n).map g := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [nnlsSlice,List.map_cons,Function.comp_apply,ih]

theorem nnlsSlice_congr {α : Type} (f g : ℕ → α) (s n : ℕ)
    (h : ∀ t, s ≤ t → t < s+n → f t = g t) : nnlsSlice f s n = nnlsSlice g s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [nnlsSlice]
    rw [h s le_rfl (by omega)]
    congr 1
    exact ih (s+1) (fun t ht hlo => h t (by omega) (by omega))

namespace Simplex

/-- Every completed Wolfe execution has the exact printed major-cycle
count. Its duration is a free parameter, not a hypothesis about the path. -/
theorem wolfe_major_count (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) : N = 4*2^k-3 := by
  obtain ⟨nnls,_⟩ := anchor_run_pullback k horacle run
  exact nnls_run_major_count k nnls

/-- The entire completed corral list is the printed recursive NNLS list
with its permanent anchor. No deletion policy or oracle tie policy is fixed. -/
theorem wolfe_completed_corrals (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) :
    nnlsSlice run.corral 1 N = (nnlsSupportList k).map
      (fun A => maintainedSet (wolfeVertices k) (Anchor.support A)) := by
  obtain ⟨nnls,_,hC,_⟩ := anchor_run_pullback k horacle run
  rw [← nnls_run_supports_exact k nnls,← nnlsSlice_map]
  apply nnlsSlice_congr
  intro t _ ht
  exact hC t (by omega)

/-- Actual completed executions exist for every valid linopt oracle; the
universal count theorem is therefore nonvacuous. -/
theorem wolfe_count_exists (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) :
    Nonempty (WolfeRun oracle (wolfeVertices k none) (4*2^k-3)) := by
  obtain ⟨nnls⟩ := nnls_count_exists_exact k
  obtain ⟨wolfe,_⟩ := anchor_run_forward k horacle nnls
  exact ⟨wolfe⟩

theorem wolfe_count_nonvacuous (k : ℕ) :
    IsVertexLinopt (wolfeVertices k) (wolfeOracle k) ∧
    Nonempty (WolfeRun (wolfeOracle k) (wolfeVertices k none) (4*2^k-3)) :=
  ⟨wolfeOracle_spec k,wolfe_count_exists k (wolfeOracle_spec k)⟩

/-- At every actual insertion the selected input vertex is strictly
cheaper than every other input vertex, including the retained anchor. -/
theorem wolfe_unique_entering (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) (m : ℕ) (hm : m < N) :
    ∃ i : Coord k, oracle (run.point m) = wolfeVertices k (some i) ∧
      inner ℝ (oracle (run.point m)) (run.point m) < ‖run.point m‖^2 ∧
      ∀ j : Option (Coord k), j ≠ some i →
        inner ℝ (oracle (run.point m)) (run.point m) < inner ℝ (wolfeVertices k j) (run.point m) := by
  obtain ⟨nnls,hpoint,_,_⟩ := anchor_run_pullback k horacle run
  obtain ⟨i,hneg,hu⟩ := nnls_run_unique_entering k nnls m hm
  have hw := (Anchor.nnls_completed nnls m hm.le).1
  have hchoice := Anchor.oracle_at_unique_gradient (anchorRadius_pos k) horacle hw i hneg hu
  have hmapped := hpoint m hm.le
  refine ⟨i,by rw [hmapped]; exact hchoice,(run.step m hm).1,?_⟩
  intro j hj
  rw [hmapped,hchoice]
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

/-- The terminal point is the explicit nonzero residual printed in the
manuscript, independently of all oracle and deletion choices. -/
theorem wolfe_terminal (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) :
    run.point N = Lift.residual (optimum k) ∧
      run.corral N = maintainedSet (wolfeVertices k) (Anchor.support (terminalIndices k)) ∧
      ‖run.point N‖^2 = a k/(1+a k) ∧ 0 < ‖run.point N‖^2 := by
  obtain ⟨nnls,hpoint,hC,_⟩ := anchor_run_pullback k horacle run
  have ht := nnls_run_terminal_state k nnls
  have hp : run.point N = Lift.residual (optimum k) := by
    rw [hpoint N le_rfl,ht.2.1,Lift.spanPoint_sub_target]
  have hn : ‖run.point N‖^2 = a k/(1+a k) := by
    rw [hp,Lift.residual_norm_sq,optimum_norm_sq]
  refine ⟨hp,by rw [hC N le_rfl,ht.1],hn,?_⟩
  rw [hn]
  exact div_pos (a_pos k) (by linarith [a_pos k])

/-- The anchor occurs in every projected minor support as well as in
every completed corral. The execution and full minor list are arbitrary. -/
theorem anchor_minor_retained (k : ℕ) {A : Finset (Coord k)} {w : Coord k → ℝ}
    (hw : ∀ i ∈ A, |w i| ≤ anchorCoefficientBound k)
    {B : Finset (Option (Coord k))} {u : Option (Coord k) → ℝ}
    {path : List (Finset (Option (Coord k)))}
    (run : CorrectionPath (AffineProjectionOn (wolfeVertices k)) (Anchor.support A)
      (Anchor.weights (anchorRadius k) A w) B u path) :
    none ∈ B ∧ ∀ C ∈ path, none ∈ C := by
  obtain ⟨B',u',old,hB,_,hpath,_⟩ := anchor_correction_pullback k run A w rfl (fun _ _ => rfl) hw
  refine ⟨by rw [hB]; exact Anchor.none_mem _,?_⟩
  intro C hC
  rw [hpath] at hC
  obtain ⟨D,_,rfl⟩ := List.mem_map.mp hC
  exact Anchor.none_mem D

end Simplex
end
end SPLP

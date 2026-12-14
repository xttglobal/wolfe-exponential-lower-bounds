/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMemoryRows
import SPLP.FullCorrectionFiniteBound

namespace SPLP.Window.MemoryWitness
noncomputable section
open scoped Classical

/-- The state is forced in every actual run, without assuming its duration. -/
theorem actual_state
    {o : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (ho : IsVertexLinopt (boxVertices 10 6) o) (hw : RespectsWord 10 6 word o)
    {N : ℕ} (run : WolfeRun o (boxVertices 10 6 ∅) N) :
    10 < N ∧ Represents 10 1 5 6 rfl rows10 (run.corral 10) (run.point 10) := by
  have hc : (10 : ℝ) ≤ 10 := le_rfl
  have h0 : Represents 10 6 0 6 rfl rows0 (run.corral 0) (run.point 0) := by
    constructor
    · change run.corral 0 = fixedCoordinates 6 0 6 rfl ''
        Set.range (vertices (prefixWidths 10 6) (windowWidths 10 6 0) Rows.empty)
      rw [run.initial_corral, initial_vertices, Set.image_singleton, fixed_anchor_vertex]
    · exact run.initial.trans (initial_fixed_point 10 6).symm
  have ht0 := represented_run_before_terminal hc rfl (by decide : 0 < 6)
    rows0 ho run 0 (Nat.zero_le _) h0
  have h1 : Represents 10 5 1 6 rfl rows1 (run.corral 1) (run.point 1) := by
    have h := (word_major_grow hc 5 0 6 rfl rfl word rows0
      support0 hw h0 (run.step 0 ht0)).2
    simpa only [transition1] using h
  have ht1 := represented_run_before_terminal hc rfl (by decide : 0 < 5)
    rows1 ho run 1 (by omega) h1
  have h2 : Represents 10 4 2 6 rfl rows2 (run.corral 2) (run.point 2) := by
    have h := (word_major_grow hc 4 1 6 rfl rfl word rows1
      support1 hw h1 (run.step 1 ht1)).2
    simpa only [transition2] using h
  have ht2 := represented_run_before_terminal hc rfl (by decide : 0 < 4)
    rows2 ho run 2 (by omega) h2
  have h3 : Represents 10 3 3 6 rfl rows3 (run.corral 3) (run.point 3) := by
    have h := (word_major_grow hc 3 2 6 rfl rfl word rows2
      support2 hw h2 (run.step 2 ht2)).2
    simpa only [transition3] using h
  have ht3 := represented_run_before_terminal hc rfl (by decide : 0 < 3)
    rows3 ho run 3 (by omega) h3
  have h4 : Represents 10 3 3 6 rfl rows4 (run.corral 4) (run.point 4) := by
    have ha : (1 : Fin 3) ∈ fixedSupport rows3 (fun i => word (3 + i.val)) := by
      rw [support3]; decide
    have hb : ∀ j ∈ fixedSupport rows3 (fun i => word (3 + i.val)), j ≤ (1 : Fin 3) := by
      rw [support3]
      intro j hj
      fin_cases j <;> simp_all
    have h := (word_major_replace hc rfl (by decide : 0 < 3) word rows3
      1 ha hb hw h3 (run.step 3 ht3)).2
    simpa only [support3, transition4] using h
  have ht4 := represented_run_before_terminal hc rfl (by decide : 0 < 3)
    rows4 ho run 4 (by omega) h4
  have h5 : Represents 10 3 3 6 rfl rows5 (run.corral 5) (run.point 5) := by
    have ha : (2 : Fin 3) ∈ fixedSupport rows4 (fun i => word (3 + i.val)) := by
      rw [support4]; decide
    have hb : ∀ j ∈ fixedSupport rows4 (fun i => word (3 + i.val)), j ≤ (2 : Fin 3) := by
      rw [support4]
      intro j hj
      fin_cases j <;> simp_all
    have h := (word_major_replace hc rfl (by decide : 0 < 3) word rows4
      2 ha hb hw h4 (run.step 4 ht4)).2
    simpa only [support4, transition5] using h
  have ht5 := represented_run_before_terminal hc rfl (by decide : 0 < 3)
    rows5 ho run 5 (by omega) h5
  have h6 : Represents 10 2 4 6 rfl rows6 (run.corral 6) (run.point 6) := by
    have h := (word_major_grow hc 2 3 6 rfl rfl word rows5
      support5 hw h5 (run.step 5 ht5)).2
    simpa only [transition6] using h
  have ht6 := represented_run_before_terminal hc rfl (by decide : 0 < 2)
    rows6 ho run 6 (by omega) h6
  have h7 : Represents 10 2 4 6 rfl rows7 (run.corral 7) (run.point 7) := by
    have ha : (2 : Fin 4) ∈ fixedSupport rows6 (fun i => word (2 + i.val)) := by
      rw [support6]; decide
    have hb : ∀ j ∈ fixedSupport rows6 (fun i => word (2 + i.val)), j ≤ (2 : Fin 4) := by
      rw [support6]
      intro j hj
      fin_cases j <;> simp_all
    have h := (word_major_replace hc rfl (by decide : 0 < 2) word rows6
      2 ha hb hw h6 (run.step 6 ht6)).2
    simpa only [support6, transition7] using h
  have ht7 := represented_run_before_terminal hc rfl (by decide : 0 < 2)
    rows7 ho run 7 (by omega) h7
  have h8 : Represents 10 1 5 6 rfl rows8 (run.corral 8) (run.point 8) := by
    have h := (word_major_grow hc 1 4 6 rfl rfl word rows7
      support7 hw h7 (run.step 7 ht7)).2
    simpa only [transition8] using h
  have ht8 := represented_run_before_terminal hc rfl (by decide : 0 < 1)
    rows8 ho run 8 (by omega) h8
  have h9 : Represents 10 1 5 6 rfl rows9 (run.corral 9) (run.point 9) := by
    have ha : (3 : Fin 5) ∈ fixedSupport rows8 (fun i => word (1 + i.val)) := by
      rw [support8]; decide
    have hb : ∀ j ∈ fixedSupport rows8 (fun i => word (1 + i.val)), j ≤ (3 : Fin 5) := by
      rw [support8]
      intro j hj
      fin_cases j <;> simp_all
    have h := (word_major_replace hc rfl (by decide : 0 < 1) word rows8
      3 ha hb hw h8 (run.step 8 ht8)).2
    simpa only [support8, transition9] using h
  have ht9 := represented_run_before_terminal hc rfl (by decide : 0 < 1)
    rows9 ho run 9 (by omega) h9
  have h10 : Represents 10 1 5 6 rfl rows10 (run.corral 10) (run.point 10) := by
    have ha : (1 : Fin 5) ∈ fixedSupport rows9 (fun i => word (1 + i.val)) := by
      rw [support9]; decide
    have hb : ∀ j ∈ fixedSupport rows9 (fun i => word (1 + i.val)), j ≤ (1 : Fin 5) := by
      rw [support9]
      intro j hj
      fin_cases j <;> simp_all
    have h := (word_major_replace hc rfl (by decide : 0 < 1) word rows9
      1 ha hb hw h9 (run.step 9 ht9)).2
    simpa only [support9, transition10] using h
  have ht10 := represented_run_before_terminal hc rfl (by decide : 0 < 1)
    rows10 ho run 10 (by omega) h10
  exact ⟨ht10, h10⟩

theorem fullSupport_univ (q n k : ℕ) (hk : q + n = k) :
    fullSupport q n k hk Finset.univ = Finset.univ := by
  ext i
  constructor
  · intro _; exact Finset.mem_univ i
  · intro _
    obtain ⟨j, rfl⟩ := (fixedEquiv q n k hk).surjective i
    apply Finset.mem_image.mpr
    refine ⟨j, ?_, rfl⟩
    cases j <;> simp [enteringSupport]

/-- The old all-lower vertex improves at the tenth completed point.
The arithmetic certificate is just sum(gamma)=0 and positivity of the scale. -/
theorem old_vertex_improves
    {o : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (ho : IsVertexLinopt (boxVertices 10 6) o) (hw : RespectsWord 10 6 word o)
    {N : ℕ} (run : WolfeRun o (boxVertices 10 6 ∅) N) :
    inner ℝ (boxVertices 10 6 Finset.univ) (run.point 10) < ‖run.point 10‖ ^ 2 := by
  let d := prefixWidths (10 : ℝ) 1
  let e := windowWidths (10 : ℝ) 1 5
  have he := (exponential_separated (le_refl (10 : ℝ)) 1 5).window_ne
  have hgamma : gammaSum rows10 Finset.univ = 0 := by
    norm_num [gammaSum, gamma10, Fin.sum_univ_succ]
  have hs := exponential_scale_pos (le_refl (10 : ℝ)) (by decide : 0 < 1) 5 rows10
  have hi := entering_column_old_point d he rows10 Finset.univ
  rw [hgamma, sub_zero, mul_one] at hi
  have hstat : ‖point d e rows10‖ ^ 2 = inner ℝ anchor (point d e rows10) :=
    Residual.point_stationarity anchor (column d e rows10) (coefficients d e rows10)
      (normal d he rows10)
  have hlocal : inner ℝ (anchor - enteringColumn d e Finset.univ) (point d e rows10) <
      ‖point d e rows10‖ ^ 2 := by
    rw [inner_sub_left, hi, ← hstat]
    exact sub_lt_self _ hs
  have hv := fixed_entering_vertex (10 : ℝ) 1 5 6 rfl Finset.univ
  rw [fullSupport_univ] at hv
  rw [← hv, (actual_state ho hw run).2.2]
  simpa only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map] using hlocal

theorem first_vertex
    {o : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (hw : RespectsWord 10 6 word o) :
    o (boxVertices 10 6 ∅) = boxVertices 10 6 Finset.univ := by
  have h := hw 6 0 rfl (by decide) rows0
  rw [show fixedCoordinates 6 0 6 rfl
    (point (prefixWidths 10 6) (windowWidths 10 6 0) rows0) =
      boxVertices 10 6 ∅ from initial_fixed_point 10 6, support0] at h
  have he : (∅ : Finset (Fin 0)) = Finset.univ := by ext i; exact Fin.elim0 i
  rwa [he, fullSupport_univ] at h

/-- Literal history of the first t generated vertices, including initialization. -/
def history {E : Type*} (o : E → E) (x : ℕ → E) (t : ℕ) : Set E :=
  {x 0} ∪ {v | ∃ j < t, o (x j) = v}

/-- A complete actual execution exists, and no actual execution's tenth point
minimizes its generated hull. This is not a conditional projection witness. -/
theorem box_memory_counterexample :
    (∃ N, Nonempty (WolfeRun (fixedTieOracle 10 6 word) (boxVertices 10 6 ∅) N)) ∧
    ∀ N (run : WolfeRun (fixedTieOracle 10 6 word) (boxVertices 10 6 ∅) N),
      10 < N ∧ ¬ (run.point 10 ∈ convexHull ℝ (history (fixedTieOracle 10 6 word) run.point 10) ∧
        ∀ z ∈ convexHull ℝ (history (fixedTieOracle 10 6 word) run.point 10),
          ‖run.point 10‖ ≤ ‖z‖) := by
  refine ⟨⟨_, (fixed_word_execution (le_refl (10 : ℝ)) 6 word).1⟩, ?_⟩
  intro N run
  have ho := fixedTieOracle_linopt (le_refl (10 : ℝ)) 6 word
  have hw := fixedTieOracle_respects (le_refl (10 : ℝ)) 6 word
  refine ⟨(actual_state ho hw run).1, ?_⟩
  rintro ⟨hmem, hmin⟩
  have hv : boxVertices 10 6 Finset.univ ∈ history (fixedTieOracle 10 6 word) run.point 10 := by
    right
    refine ⟨0, by decide, ?_⟩
    rw [run.initial]
    exact first_vertex hw
  exact (not_le_of_gt (old_vertex_improves ho hw run))
    (FullCorrection.certificate_of_minimum hmem hmin _ hv)

end
end SPLP.Window.MemoryWitness


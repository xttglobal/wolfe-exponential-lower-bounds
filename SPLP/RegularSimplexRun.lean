/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RegularSimplexCorrection
import SPLP.ComputedCorrection

/-! The threshold invariant applies to actual Wolfe prefixes with arbitrary
vertex-returning oracles and either permitted zero-deletion convention. -/
namespace SPLP.RegularSimplex
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

theorem major_step {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {C : Finset α} {z : α → ℝ} (hz : AffineProjectionOn (vertex a w) C z)
    (hpos : ∀ i ∈ C, 0 < z i)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    {C' : Set (EuclideanSpace ℝ α)} {y' : EuclideanSpace ℝ α} {n : ℕ}
    (run : WolfeMajorCycle o (maintainedSet (vertex a w) C)
      (weightedPoint (vertex a w) C z) C' y' n)
    {e : α} (he : o (weightedPoint (vertex a w) C z) = vertex a w e) :
    e ∉ C ∧ a e < threshold a C ∧ ∃ B u,
      B ⊆ insert e C ∧ AffineProjectionOn (vertex a w) B u ∧
      (∀ i ∈ B, 0 < u i) ∧ maintainedSet (vertex a w) B = C' ∧
      weightedPoint (vertex a w) B u = y' ∧ threshold a B < threshold a C ∧
      ∀ i ∈ insert e C, i ∉ B → threshold a B ≤ a i := by
  have himp := run.1
  rw [he] at himp
  obtain ⟨hne, hlow⟩ := (improving_iff hw hz e).mp himp
  have hC : C.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1]; norm_num)
  have ht := threshold_insert hC hne hlow
  let v : α → ℝ := Function.update z e 0
  have hv (i : α) (hi : i ∈ C) : v i = z i := by
    simp [v, ne_of_mem_of_not_mem hi hne]
  have hv0 : v e = 0 := by simp [v]
  have hs : ∑ i ∈ insert e C, v i = 1 := by
    rw [Finset.sum_insert hne, hv0, zero_add]
    exact (Finset.sum_congr rfl hv).trans hz.1
  have hp : weightedPoint (vertex a w) (insert e C) v = weightedPoint (vertex a w) C z := by
    unfold weightedPoint
    rw [Finset.sum_insert hne, hv0, zero_smul, zero_add]
    exact Finset.sum_congr rfl (fun i hi => by rw [hv i hi])
  have hset : maintainedSet (vertex a w) (insert e C) =
      insert (o (weightedPoint (vertex a w) C z)) (maintainedSet (vertex a w) C) := by
    simp [maintainedSet, he, Set.image_insert_eq]
  obtain ⟨B, u, path, hn, hpath, hB, hu⟩ :=
    run.fixed_labels (vertex a w) (affineIndependent a hw) (insert e C) v hset hs hp
  have hminor := hpath.to_minor
  have hnonneg : ∀ i ∈ insert e C, 0 ≤ v i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hv0]
    · rw [hv i hi]; exact (hpos i hi).le
  have hzero : ∀ i ∈ insert e C, v i = 0 → a i < threshold a (insert e C) := by
    intro i hi hvi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ht.1
    · have h := hpos i hi
      rw [hv i hi] at hvi
      linarith
  obtain ⟨hdec, hremoved⟩ := correction_from_entry hw hminor hnonneg hzero
  exact ⟨hne, hlow, B, u, hminor.output_subset, hminor.output_projection.1,
    hminor.output_projection.2, hB, hu, hdec.trans_lt ht.2, hremoved⟩

theorem singleton_projection (a : EuclideanSpace ℝ α) (w : ℝ) (i : α) :
    AffineProjectionOn (vertex a w) {i} (fun _ => 1) := by
  constructor
  · simp
  · intro x hx
    have he : x = vertex a w i := by simpa [maintainedSet] using hx
    simp [he, weightedPoint]

/-- H is the set of distinct vertices ever generated, including the start.
Every discarded member has height above the current threshold. -/
theorem prefix_history {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} {i₀ : α} (hi₀ : i₀ ∈ Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : ∀ y, ∃ e ∈ Q, o y = vertex a w e) {N : ℕ}
    (run : WolfePrefix o (vertex a w i₀) N) {m : ℕ} (hm : m ≤ N) :
    ∃ C z H, maintainedSet (vertex a w) C = run.corral m ∧
      weightedPoint (vertex a w) C z = run.point m ∧
      AffineProjectionOn (vertex a w) C z ∧ (∀ i ∈ C, 0 < z i) ∧
      C ⊆ H ∧ H ⊆ Q ∧ H.card = m + 1 ∧
      ∀ i ∈ H, i ∉ C → threshold a C ≤ a i := by
  induction m with
  | zero =>
    refine ⟨{i₀}, (fun _ => 1), {i₀}, ?_, ?_, singleton_projection a w i₀,
      (by intro i hi; norm_num), Finset.Subset.refl _, Finset.singleton_subset_iff.mpr hi₀,
      by simp, fun _ hi hn => (hn hi).elim⟩
    · simp [run.initial_corral, maintainedSet]
    · simp [run.initial, weightedPoint]
  | succ m ih =>
    obtain ⟨C, z, H, hC, hy, hz, hpos, hCH, hHQ, hcard, hdiscard⟩ := ih (by omega)
    obtain ⟨e, heQ, he⟩ := ho (run.point m)
    have hstep := run.step m (by omega)
    rw [← hC, ← hy] at hstep
    have he' : o (weightedPoint (vertex a w) C z) = vertex a w e := by rwa [hy]
    obtain ⟨hne, hlow, B, u, hsub, hproj, hpos', hB, hu, hdec, hremoved⟩ :=
      major_step hw hz hpos hstep he'
    have heH : e ∉ H := by
      intro heH
      exact (not_lt_of_ge (hdiscard e heH hne)) hlow
    refine ⟨B, u, insert e H, hB, hu, hproj, hpos',
      hsub.trans (Finset.insert_subset_insert e hCH), Finset.insert_subset heQ hHQ, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem heH, hcard]
    · intro i hi hn
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hremoved i (Finset.mem_insert_self _ _) hn
      · by_cases hiC : i ∈ C
        · exact hremoved i (Finset.mem_insert_of_mem hiC) hn
        · exact hdec.le.trans (hdiscard i hi hiC)

/-- Every actual prefix has at most |Q|-1 insertions, even if the oracle
chooses any improving vertex rather than the best one. -/
theorem prefix_bound {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} {i₀ : α} (hi₀ : i₀ ∈ Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : ∀ y, ∃ e ∈ Q, o y = vertex a w e) {N : ℕ}
    (run : WolfePrefix o (vertex a w i₀) N) : N ≤ Q.card - 1 := by
  obtain ⟨C, z, H, _, _, _, _, _, hHQ, hcard, _⟩ := prefix_history hw hi₀ ho run le_rfl
  have hc := Finset.card_le_card hHQ
  omega

theorem run_bound {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} {i₀ : α} (hi₀ : i₀ ∈ Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : ∀ y, ∃ e ∈ Q, o y = vertex a w e) {N : ℕ}
    (run : WolfeRun o (vertex a w i₀) N) : N ≤ Q.card - 1 :=
  prefix_bound hw hi₀ ho run.toPrefix

end
end SPLP.RegularSimplex

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RegularSimplexRun
import SPLP.WolfePrefixOperations

namespace SPLP
noncomputable section
open scoped Classical

/-- Every feasible affine correction admits an actual finite execution. -/
theorem affine_correction_exists {α κ : Type} [Fintype α] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ α) (A : Finset κ) (v : κ → ℝ)
    (hv : ∀ i ∈ A, 0 ≤ v i) (hs : ∑ i ∈ A, v i = 1) :
    ∃ B u path, CorrectionPath (AffineProjectionOn p) A v B u path := by
  let project (B : Finset κ) : κ → ℝ :=
    if hB : B.Nonempty then Classical.choose (affineProjectionOn_exists p B hB) else fun _ => 0
  have hproj (B : Finset κ) (hB : B.Nonempty) : AffineProjectionOn p B (project B) := by
    simp only [project, dif_pos hB]
    exact Classical.choose_spec (affineProjectionOn_exists p B hB)
  exact ⟨_, _, _, ComputedCorrection.execute_spec p project hproj A.card [] A v le_rfl hv hs⟩

def WolfePrefix.append {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o : E → E} {x : E} {N : ℕ} (run : WolfePrefix o x N)
    {C : Set E} {y : E} {n : ℕ}
    (h : WolfeMajorCycle o (run.corral N) (run.point N) C y n) : WolfePrefix o x (N + 1) where
  point m := if m ≤ N then run.point m else y
  corral m := if m ≤ N then run.corral m else C
  minorCount m := if m < N then run.minorCount m else n
  initial := by simp [run.initial]
  initial_corral := by simp [run.initial_corral]
  step m hm := by
    by_cases hlt : m < N
    · simpa only [if_pos hlt, if_pos hlt.le, if_pos (show m + 1 ≤ N by omega)] using run.step m hlt
    · have he : m = N := by omega
      subst m
      simpa using h

namespace RegularSimplex
variable {α : Type} [Fintype α] [DecidableEq α]

theorem major_exists {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {C : Finset α} {z : α → ℝ} (hz : AffineProjectionOn (vertex a w) C z)
    (hpos : ∀ i ∈ C, 0 < z i) {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    {e : α} (he : o (weightedPoint (vertex a w) C z) = vertex a w e)
    (himp : inner ℝ (o (weightedPoint (vertex a w) C z)) (weightedPoint (vertex a w) C z) <
      ‖weightedPoint (vertex a w) C z‖ ^ 2) :
    ∃ B y n, WolfeMajorCycle o (maintainedSet (vertex a w) C)
      (weightedPoint (vertex a w) C z) B y n := by
  have hne : e ∉ C := ((improving_iff hw hz e).mp (by rwa [he] at himp)).1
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
  have hnonneg : ∀ i ∈ insert e C, 0 ≤ v i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hv0]
    · rw [hv i hi]; exact (hpos i hi).le
  obtain ⟨B, u, path, hc⟩ := affine_correction_exists (vertex a w) (insert e C) v hnonneg hs
  refine ⟨_, _, path.length, WolfeMajorCycle.of_fixed_labels (vertex a w) (affineIndependent a hw)
    (insert e C) B v u path himp hset hnonneg hs hp ?_ ?_ hc rfl rfl⟩
  · intro i _ hi
    rw [he] at hi
    have hie := (affineIndependent a hw).injective hi
    simpa [hie] using hv0
  · intro i hi hni
    have hiC : i ∈ C := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hni he.symm).elim
      · exact hi
    rw [hv i hiC]
    exact hpos i hiC

/-- A nonterminal prefix always has a legal next cycle; boundedness is
therefore termination, not merely a bound on already completed runs. -/
theorem prefix_extend {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} {i₀ : α} (hi₀ : i₀ ∈ Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : ∀ y, ∃ e ∈ Q, o y = vertex a w e) {N : ℕ}
    (run : WolfePrefix o (vertex a w i₀) N)
    (himp : inner ℝ (o (run.point N)) (run.point N) < ‖run.point N‖ ^ 2) :
    ∃ C y n, WolfeMajorCycle o (run.corral N) (run.point N) C y n := by
  obtain ⟨C, z, H, hC, hy, hz, hpos, _⟩ := prefix_history hw hi₀ ho run le_rfl
  obtain ⟨e, _, he⟩ := ho (run.point N)
  rw [← hC, ← hy]
  exact major_exists hw hz hpos (by rwa [hy]) (by rwa [hy])

/-- From every vertex start there is a completed run, and every actual
prefix under either deletion convention has length at most |Q|-1. -/
theorem termination {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {Q : Finset α} {i₀ : α} (hi₀ : i₀ ∈ Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : ∀ y, ∃ e ∈ Q, o y = vertex a w e) :
    ∃ N ≤ Q.card - 1, Nonempty (WolfeRun o (vertex a w i₀) N) := by
  have hzero : Nonempty (WolfePrefix o (vertex a w i₀) 0) :=
    ⟨⟨fun _ => vertex a w i₀, fun _ => {vertex a w i₀}, fun _ => 0,
      rfl, rfl, fun m hm => (Nat.not_lt_zero m hm).elim⟩⟩
  have hbad : ∃ N, ¬Nonempty (WolfePrefix o (vertex a w i₀) N) := by
    refine ⟨Q.card, ?_⟩
    rintro ⟨run⟩
    have hb := prefix_bound hw hi₀ ho run
    have hQ := Finset.card_pos.mpr (show Q.Nonempty from ⟨i₀, hi₀⟩)
    omega
  let M := Nat.find hbad
  have hM : ¬Nonempty (WolfePrefix o (vertex a w i₀) M) := Nat.find_spec hbad
  have hMpos : 0 < M := by
    by_contra h
    have he : M = 0 := by omega
    rw [he] at hM
    exact hM hzero
  have hprev : Nonempty (WolfePrefix o (vertex a w i₀) (M - 1)) := by
    by_contra h
    exact Nat.find_min hbad (show M - 1 < M by omega) h
  obtain ⟨run⟩ := hprev
  have hstop : ‖run.point (M - 1)‖ ^ 2 ≤ inner ℝ (o (run.point (M - 1))) (run.point (M - 1)) := by
    by_contra h
    obtain ⟨C, y, n, hn⟩ := prefix_extend hw hi₀ ho run (lt_of_not_ge h)
    have he : M - 1 + 1 = M := by omega
    have hex := run.append hn
    rw [he] at hex
    exact hM ⟨hex⟩
  exact ⟨M - 1, prefix_bound hw hi₀ ho run, ⟨run.complete hstop⟩⟩

/-- Normalization includes arbitrary translations and either sign of w. -/
theorem vertex_translation (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0) (i : α) :
    vertex (w⁻¹ • p) w i = p + w • WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0) := by
  ext j
  simp only [vertex, WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp <;> ring

end RegularSimplex
end
end SPLP

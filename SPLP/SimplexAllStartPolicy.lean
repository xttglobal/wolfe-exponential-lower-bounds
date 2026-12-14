/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAllStartCounts

namespace SPLP.Simplex
noncomputable section

theorem wolfe_level_run_splice (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j t) N) :
    ∃ joined : WolfeRun o (wolfeVertices k none)
        (canonicalPairTime j.val+(N-startAcquisitionCycles t)),
      ∀ m,startAcquisitionCycles t≤m → m≤N →
        joined.point (canonicalPairTime j.val+(m-startAcquisitionCycles t))=run.point m ∧
        joined.corral (canonicalPairTime j.val+(m-startAcquisitionCycles t))=run.corral m := by
  have ha := wolfe_level_run_at_least_acquisition k j t ho run
  obtain ⟨joined,hs,_⟩ := wolfe_level_prefix_splice k j t ho run.toPrefix ha
  have hstop : ‖joined.point (canonicalPairTime j.val+(N-startAcquisitionCycles t))‖^2≤
      inner ℝ (o (joined.point (canonicalPairTime j.val+(N-startAcquisitionCycles t))))
        (joined.point (canonicalPairTime j.val+(N-startAcquisitionCycles t))) := by
    rw [(hs N ha le_rfl).1]
    exact run.terminal
  exact ⟨joined.complete hstop,hs⟩

/-- Completed points and corrals, not merely total counts, agree under
arbitrary valid oracle policies and either allowed deletion convention. -/
theorem wolfe_level_policy_independent (k : ℕ) (j : Fin k) (t : Fin 3)
    {o₁ o₂ : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho₁ : IsVertexLinopt (wolfeVertices k) o₁) (ho₂ : IsVertexLinopt (wolfeVertices k) o₂)
    {N₁ N₂ : ℕ} (run₁ : WolfeRun o₁ (startVertex k j t) N₁)
    (run₂ : WolfeRun o₂ (startVertex k j t) N₂) :
    N₁=N₂ ∧ ∀ m≤N₁,run₁.corral m=run₂.corral m ∧ run₁.point m=run₂.point m := by
  have he : N₂=N₁ := (wolfe_level_major_count k j t ho₂ run₂).trans
    (wolfe_level_major_count k j t ho₁ run₁).symm
  subst N₂
  refine ⟨rfl,?_⟩
  intro m hm
  by_cases ha : startAcquisitionCycles t≤m
  · obtain ⟨joined₁,hs₁⟩ := wolfe_level_run_splice k j t ho₁ run₁
    obtain ⟨joined₂,hs₂⟩ := wolfe_level_run_splice k j t ho₂ run₂
    have he := (wolfe_policy_independent k ho₁ ho₂ joined₁ joined₂).2
      (canonicalPairTime j.val+(m-startAcquisitionCycles t)) (by omega)
    rw [(hs₁ m ha hm).1,(hs₂ m ha hm).1,(hs₁ m ha hm).2,(hs₂ m ha hm).2] at he
    exact he
  · have hbound : m<3 := by
      unfold startAcquisitionCycles at ha
      split_ifs at ha <;> omega
    have hcases : m=0 ∨ m=1 ∨ m=2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [run₁.initial_corral,run₂.initial_corral,run₁.initial,run₂.initial]
      exact ⟨rfl,rfl⟩
    · have h₁ := wolfe_level_prefix_first k j t ho₁ run₁.toPrefix hm
      have h₂ := wolfe_level_prefix_first k j t ho₂ run₂.toPrefix hm
      exact ⟨h₁.1.trans h₂.1.symm,h₁.2.1.trans h₂.2.1.symm⟩
    · have ht : t=0 := by
        by_contra ht
        simp [startAcquisitionCycles,ht] at ha
      subst t
      by_cases hj : j.val=0
      · have h₁ := wolfe_p_first_level_prefix_two k j hj ho₁ run₁.toPrefix hm
        have h₂ := wolfe_p_first_level_prefix_two k j hj ho₂ run₂.toPrefix hm
        exact ⟨h₁.1.trans h₂.1.symm,h₁.2.1.trans h₂.2.1.symm⟩
      · have h₁ := wolfe_p_later_prefix_two k j (by omega) ho₁ run₁.toPrefix hm
        have h₂ := wolfe_p_later_prefix_two k j (by omega) ho₂ run₂.toPrefix hm
        exact ⟨h₁.1.trans h₂.1.symm,h₁.2.1.trans h₂.2.1.symm⟩

theorem wolfe_base_run_splice (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k (some none)) N) :
    ∃ joined : WolfeRun o (wolfeVertices k none) (1+(N-1)),
      ∀ m,1≤m → m≤N → joined.point (1+(m-1))=run.point m ∧
        joined.corral (1+(m-1))=run.corral m := by
  have hN : 0<N := by rw [wolfe_base_major_count k ho run];exact wolfe_canonical_count_pos k
  obtain ⟨joined,hs⟩ := wolfe_base_prefix_splice k ho run.toPrefix hN
  have hstop : ‖joined.point (1+(N-1))‖^2≤ inner ℝ (o (joined.point (1+(N-1))))
      (joined.point (1+(N-1))) := by
    rw [(hs N hN le_rfl).1]
    exact run.terminal
  exact ⟨joined.complete hstop,hs⟩

theorem wolfe_base_policy_independent (k : ℕ)
    {o₁ o₂ : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho₁ : IsVertexLinopt (wolfeVertices k) o₁) (ho₂ : IsVertexLinopt (wolfeVertices k) o₂)
    {N₁ N₂ : ℕ} (run₁ : WolfeRun o₁ (wolfeVertices k (some none)) N₁)
    (run₂ : WolfeRun o₂ (wolfeVertices k (some none)) N₂) :
    N₁=N₂ ∧ ∀ m≤N₁,run₁.corral m=run₂.corral m ∧ run₁.point m=run₂.point m := by
  have he : N₂=N₁ := (wolfe_base_major_count k ho₂ run₂).trans (wolfe_base_major_count k ho₁ run₁).symm
  subst N₂
  refine ⟨rfl,?_⟩
  intro m hm
  by_cases hp : 0<m
  · obtain ⟨joined₁,hs₁⟩ := wolfe_base_run_splice k ho₁ run₁
    obtain ⟨joined₂,hs₂⟩ := wolfe_base_run_splice k ho₂ run₂
    have he := (wolfe_policy_independent k ho₁ ho₂ joined₁ joined₂).2 (1+(m-1)) (by omega)
    rw [(hs₁ m hp hm).1,(hs₂ m hp hm).1,(hs₁ m hp hm).2,(hs₂ m hp hm).2] at he
    exact he
  · have he : m=0 := by omega
    subst m
    rw [run₁.initial_corral,run₂.initial_corral,run₁.initial,run₂.initial]
    exact ⟨rfl,rfl⟩

theorem wolfe_all_start_policy_independent (k : ℕ) (i : Option (Coord k))
    {o₁ o₂ : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho₁ : IsVertexLinopt (wolfeVertices k) o₁) (ho₂ : IsVertexLinopt (wolfeVertices k) o₂)
    {N₁ N₂ : ℕ} (run₁ : WolfeRun o₁ (wolfeVertices k i) N₁)
    (run₂ : WolfeRun o₂ (wolfeVertices k i) N₂) :
    N₁=N₂ ∧ ∀ m≤N₁,run₁.corral m=run₂.corral m ∧ run₁.point m=run₂.point m := by
  rcases i with _ | (_ | ⟨j,t⟩)
  · exact wolfe_policy_independent k ho₁ ho₂ run₁ run₂
  · exact wolfe_base_policy_independent k ho₁ ho₂ run₁ run₂
  · exact wolfe_level_policy_independent k j t ho₁ ho₂ run₁ run₂

end
end SPLP.Simplex

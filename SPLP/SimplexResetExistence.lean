/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetPair
import SPLP.ResetBoundaryExistence

namespace SPLP.Simplex
noncomputable section

def resetFullWeights (k : ℕ) : Option (Option (TerminalIndex k)) → ℝ :=
  Reset.resetWeights (oldTerminalWeights k)
    (Reset.beta (a k) (height (k+1)) (oscillation (k+1)) (a k))
    (Reset.gamma (a k) (height (k+1)) (oscillation (k+1)) (a k))

theorem reset_full_projection_certificate (k : ℕ) :
    AffineProjectionOn (resetFamily k) Finset.univ (resetFullWeights k) := by
  let v : TerminalIndex k → Space (k+1) := fun i => pad k (terminalVertex k i)
  have hvz (i : TerminalIndex k) : inner ℝ (v i) (∑ j,oldTerminalWeights k j • v j)=a k := by
    rw [show (∑ j,oldTerminalWeights k j • v j)=pad k (optimum k) from padded_terminal_combination k]
    exact (pad_inner k _ _).trans (terminalVertex_inner_optimum k i)
  have hvp (i : TerminalIndex k) : inner ℝ (v i) (p (Fin.last k))=a k/2 := by
    rw [pad_inner_new_p,terminalVertex_inner_optimum]
  exact (Reset.reset_affine_projection v (oldTerminalWeights k) _ _
    (a_pos k) (height_pos _) le_rfl (oldTerminalWeights_sum k) hvz hvp
    (fun i => pad_inner_new_s k (terminalVertex k i))
    (new_p_inner_self k) (new_s_inner_self k) (new_p_inner_s k)).1

def resetBoundary (k : ℕ) : ℝ :=
  Reset.boundaryFraction (Reset.firstT (a k) (height (k+1)) (oscillation (k+1)))
    (Reset.beta (a k) (height (k+1)) (oscillation (k+1)) (a k))

theorem reset_boundary_maximal (k : ℕ) :
    MaximalFeasibleStep Finset.univ (resetWarmWeights k) (resetFullWeights k) (resetBoundary k) := by
  obtain ⟨_,hb,hγ,hs⟩ := Reset.printed_reset_projection_signs k (q := a k) le_rfl
  exact Reset.first_boundary_maximal (oldTerminalWeights k) (oldTerminalWeights_pos k)
    (Reset.firstT_bounds (h := height (k+1)) (a_pos k) (a_le_one k) (parameter_slack k).2.2.2.2)
    hb hγ hs

theorem reset_boundary_zeros (k : ℕ) :
    Finset.univ.filter (fun i => mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k) i=0)=
      Finset.univ\resetPair k := by
  obtain ⟨_,hb,hγ,hs⟩ := Reset.printed_reset_projection_signs k (q := a k) le_rfl
  have hc := Reset.first_boundary_coefficients (oldTerminalWeights k)
    (Reset.firstT_bounds (h := height (k+1)) (a_pos k) (a_le_one k) (parameter_slack k).2.2.2.2)
    hb hγ hs
  ext i
  rcases i with _ | (_ | i)
  · have hn : mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k) none≠0 :=
      ne_of_gt hc.2.2
    simp [resetPair,hn]
  · have hn : mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k) (some none)≠0 :=
      ne_of_gt hc.2.1
    simp [resetPair,hn]
  · have hz := hc.1 i
    change mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k) (some (some i))=0 at hz
    simp [hz,resetPair]

/-- An explicit two-projection reset execution with simultaneous tied
 deletion. In particular, the universal completed-execution conclusions are
 nonvacuous at every level. -/
theorem reset_correction_exists (k : ℕ) :
    MinorCorrection (resetFamily k) Finset.univ (resetWarmWeights k)
      (resetPair k) (resetPairWeights k) 2 := by
  have hbad : ∃ i∈(Finset.univ : Finset (Option (Option (TerminalIndex k)))),resetFullWeights k i≤0 := by
    refine ⟨some (some none),Finset.mem_univ _,?_⟩
    have hb := (Reset.printed_reset_projection_signs k (q := a k) le_rfl).2.1
    exact (mul_neg_of_neg_of_pos hb (oldTerminalWeights_pos k none)).le
  have hD : AllowedDeletion Finset.univ
      (mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k))
      (Finset.univ\resetPair k) := by
    refine ⟨?_,?_,Or.inr (reset_boundary_zeros k).symm⟩
    · exact ⟨some (some none),by simp [resetPair]⟩
    · rw [reset_boundary_zeros]
  have hnext : MinorCorrection (resetFamily k) (Finset.univ\(Finset.univ\resetPair k))
      (mixWeights (resetWarmWeights k) (resetFullWeights k) (resetBoundary k))
      (resetPair k) (resetPairWeights k) 1 := by
    have he : (Finset.univ\(Finset.univ\resetPair k))=resetPair k := by ext i;simp
    rw [he]
    exact .accept (reset_pair_projection_certificate k) (resetPairWeights_pos k)
  exact .delete (reset_full_projection_certificate k) hbad (reset_boundary_maximal k) hD hnext

end
end SPLP.Simplex

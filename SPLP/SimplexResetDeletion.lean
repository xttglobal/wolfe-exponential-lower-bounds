/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetSupports
import SPLP.SimplexTerminalWeights

namespace SPLP.Simplex
noncomputable section

theorem padded_terminal_combination (k : ℕ) :
    (∑ i,oldTerminalWeights k i • pad k (terminalVertex k i))=pad k (optimum k) := by
  change (∑ i,oldTerminalWeights k i • padLinear k (terminalVertex k i))=padLinear k (optimum k)
  rw [← oldTerminalWeights_point k,map_sum]
  simp only [map_smul]

/-- The full old terminal support uses q=a_k in the exact reset equations. -/
theorem reset_full_projection_unique (k : ℕ)
    {w : Option (Option (TerminalIndex k)) → ℝ}
    (hw : AffineProjectionOn (resetFamily k) Finset.univ w) :
    w=Reset.resetWeights (oldTerminalWeights k)
      (Reset.beta (a k) (height (k+1)) (oscillation (k+1)) (a k))
      (Reset.gamma (a k) (height (k+1)) (oscillation (k+1)) (a k)) := by
  let v : TerminalIndex k → Space (k+1) := fun i => pad k (terminalVertex k i)
  have hvz (i : TerminalIndex k) : inner ℝ (v i) (∑ j,oldTerminalWeights k j • v j)=a k := by
    rw [show (∑ j,oldTerminalWeights k j • v j)=pad k (optimum k) from padded_terminal_combination k]
    exact (pad_inner k _ _).trans (terminalVertex_inner_optimum k i)
  have hvp (i : TerminalIndex k) : inner ℝ (v i) (p (Fin.last k))=a k/2 := by
    rw [pad_inner_new_p,terminalVertex_inner_optimum]
  exact Reset.reset_projection_unique v (oldTerminalWeights k) _ _
    (resetFamily_linearIndependent k).affineIndependent (a_pos k) (height_pos _) le_rfl
    (oldTerminalWeights_sum k) hvz hvp (fun i => pad_inner_new_s k (terminalVertex k i))
    (new_p_inner_self k) (new_s_inner_self k) (new_p_inner_s k) hw

/-- The actual first corral's weights after inserting s with weight zero. -/
def resetWarmWeights (k : ℕ) : Option (Option (TerminalIndex k)) → ℝ :=
  Reset.resetWeights (oldTerminalWeights k)
    (1-Reset.firstT (a k) (height (k+1)) (oscillation (k+1)))
    (Reset.firstT (a k) (height (k+1)) (oscillation (k+1)))

/-- Deletion of the entire old corral on the literal reference input, for
 every complete legal minor correction and every allowed deletion order. -/
theorem reset_deletes_all_old (k : ℕ) {B : Finset (Option (Option (TerminalIndex k)))}
    {w : Option (Option (TerminalIndex k)) → ℝ} {n : ℕ}
    (run : MinorCorrection (resetFamily k) Finset.univ (resetWarmWeights k) B w n) :
    B=resetPair k := by
  obtain ⟨_,hb,hγ,hs⟩ := Reset.printed_reset_projection_signs k (q := a k) le_rfl
  exact Reset.delete_entire_old_support (fun i => pad k (terminalVertex k i))
    (p (Fin.last k)) (s (Fin.last k)) (oldTerminalWeights k) (oldTerminalWeights_pos k)
    (Reset.firstT_bounds (h := height (k+1)) (a_pos k) (a_le_one k) (parameter_slack k).2.2.2.2)
    hb hγ hs (fun _ => reset_full_projection_unique k)
    (fun A hA _ hw => reset_support_projection_signs k A hA hw) run

end
end SPLP.Simplex

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTerminalGeometry

namespace SPLP.Simplex
noncomputable section

/-- The printed barycentric weights on the terminal family itself. -/
def oldTerminalWeights (k : ℕ) : TerminalIndex k → ℝ
  | none => a k
  | some (j,_) => a k*(64:ℝ)^(j.val+1)/2

theorem oldTerminalWeights_pos (k : ℕ) (i : TerminalIndex k) : 0<oldTerminalWeights k i := by
  rcases i with _ | ⟨j,b⟩
  · exact a_pos k
  · dsimp [oldTerminalWeights]
    have ha := a_pos k
    positivity

theorem oldTerminalWeights_sum (k : ℕ) : ∑ i,oldTerminalWeights k i=1 := by
  have hs := terminalWeight_sum k
  simpa only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,
    oldTerminalWeights,terminalWeight,Fin.reduceEq,if_true,if_false,zero_add] using hs

theorem oldTerminalWeights_point (k : ℕ) :
    ∑ i,oldTerminalWeights k i • terminalVertex k i=optimum k := by
  have hs := terminalWeight_combination k
  simpa only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,
    oldTerminalWeights,terminalWeight,terminalVertex,terminalMap,Fin.reduceEq,if_true,if_false,
    Bool.false_eq_true,vertices_none,vertices_p,vertices_r,vertices_s,zero_smul,zero_add,add_zero,add_comm] using hs

theorem terminalVertex_inner_optimum (k : ℕ) (i : TerminalIndex k) :
    inner ℝ (terminalVertex k i) (optimum k)=a k := by
  apply terminal_inner_optimum
  rw [← terminalVertex_range]
  exact Set.mem_range_self i

theorem terminalSet_corral (k : ℕ) : IsCorralAt (terminalSet k) (optimum k) := by
  have h := corral_of_positive_stationarity (terminalVertex k) (terminalVertex_affineIndependent k)
    (oldTerminalWeights k) (oldTerminalWeights_pos k) (oldTerminalWeights_sum k) (a k)
    (fun i => by rw [oldTerminalWeights_point];exact terminalVertex_inner_optimum k i)
  rwa [oldTerminalWeights_point,terminalVertex_range] at h

end
end SPLP.Simplex

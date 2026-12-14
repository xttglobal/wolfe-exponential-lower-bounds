/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterReplay
import SPLP.CounterResidual

namespace SPLP.Counter
noncomputable section

/-- Replay gives an exactly zero last coordinate at each positive even state. -/
theorem closedPoint_double_last {c : ℝ} {b m : ℕ} (hm0 : 0<m) (hm : m≤2^b) :
    closedPoint c (b+1) (2*m) (Fin.last (b+1)) = 0 := by
  rw [closedPoint_double hm0 hm]
  simp

/-- Every box counter in dimension at least three makes a tied nonterminal
 oracle call after its second insertion. -/
theorem wolfeRun_nonterminal_tied_call {c : ℝ} (hc : 3≤c) {b N : ℕ}
    (run : WolfeRun (boxOracle c (b+2)) (vertex (widths c (b+2)) ∅) N) :
    2<N ∧ ∃ v ∈ box c (b+2), v ≠ boxOracle c (b+2) (run.point 2) ∧
      inner ℝ v (run.point 2) = inner ℝ (boxOracle c (b+2) (run.point 2)) (run.point 2) := by
  have hN := wolfeRun_length hc run
  have hpow : 2<2^(b+2) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (by omega : 2≤b+2)
    norm_num at h
    omega
  have hp := (wolfeRun_prefix hc run 2 (by omega) hpow.le).1
  have hzero : closedPoint c (b+2) 2 (Fin.last (b+2)) = 0 := by
    simpa using (closedPoint_double_last (c := c) (b := b+1) (m := 1)
      (by omega) (Nat.one_le_two_pow))
  refine ⟨by omega,?_⟩
  rw [hp]
  exact linopt_tie_of_zero (by linarith) (b+2) _
    (closedPoint_stationarity hc hpow).symm _ hzero

end
end SPLP.Counter

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTwoK1
import SPLP.CounterTwoK2
import SPLP.CounterTwoK3
import SPLP.CounterTwoK4
import SPLP.CounterTwoK5
import SPLP.CounterTwoK6
import SPLP.CounterTwoK7
import SPLP.CounterTwoK8

namespace SPLP.Counter
noncomputable section

/-- The eight counts printed in the implementation remark, indexed by k-1. -/
def twoCounts : Fin 8 → ℕ := ![1, 2, 4, 7, 9, 12, 22, 31]

/-- All eight c=2 instances have a completed literal Wolfe run, and every
legal completed run has exactly the printed major-cycle count. This includes
both deletion conventions and arbitrary internal vertex labeling. -/
theorem two_counts_exact (b : Fin 8) :
    Nonempty (WolfeRun (boxOracle 2 b.val) (vertex (widths 2 b.val) ∅) (twoCounts b)) ∧
    ∀ N, WolfeRun (boxOracle 2 b.val) (vertex (widths 2 b.val) ∅) N → N = twoCounts b := by
  fin_cases b
  · exact CounterTwo.K1.exact_run
  · exact CounterTwo.K2.exact_run
  · exact CounterTwo.K3.exact_run
  · exact CounterTwo.K4.exact_run
  · exact CounterTwo.K5.exact_run
  · exact CounterTwo.K6.exact_run
  · exact CounterTwo.K7.exact_run
  · exact CounterTwo.K8.exact_run

end
end SPLP.Counter

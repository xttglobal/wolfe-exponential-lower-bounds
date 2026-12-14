/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinLists

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem listExpectation_append (b : ℝ) (a c : ℕ) (f : List (ι → Bool) → ℝ) :
    listExpectation b (a + c) f =
      listExpectation b a (fun xs => listExpectation b c (fun ys => f (xs ++ ys))) := by
  induction a generalizing f with
  | zero => simp only [Nat.zero_add, listExpectation, List.nil_append]
  | succ a ih =>
    simp only [Nat.succ_add, listExpectation]
    apply congrArg (expectation b)
    funext w
    exact ih (fun ws => f (w :: ws))

end
end SPLP.FiniteCoins

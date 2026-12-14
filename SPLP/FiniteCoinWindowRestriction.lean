/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinCoordinateLaw

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def restrictWindowWord (q n k : ℕ) (hk : q + n = k) (w : Fin k → Bool) : Fin n → Bool :=
  fun i => w ⟨q + i.val, by omega⟩

/-- Every suffix window of an independent word has its own product law.
The unused prefix is integrated out, with no condition on its values. -/
theorem expectation_restrictWindowWord (b : ℝ) (q n k : ℕ) (hk : q + n = k)
    (f : (Fin n → Bool) → ℝ) :
    expectation b (fun w : Fin k → Bool => f (restrictWindowWord q n k hk w)) = expectation b f := by
  subst k
  have h := expectation_coordinate_equiv b (finSumFinEquiv : Fin q ⊕ Fin n ≃ Fin (q + n))
    (fun w : Fin q ⊕ Fin n → Bool => f (fun i => w (Sum.inr i)))
  rw [expectation_sum_coordinates] at h
  simp only [Sum.elim_inr, expectation_const] at h
  exact h.symm

end
end SPLP.FiniteCoins

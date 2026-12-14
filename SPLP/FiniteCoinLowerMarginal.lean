/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinWordPairs

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def extendLastWord {n : ℕ} (u : Fin n → Bool) (v : Unit → Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases (v ()) u

def lastWordEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) × (Unit → Bool)) where
  toFun w := (fun i => w i.castSucc, fun _ => w (Fin.last n))
  invFun p := extendLastWord p.1 p.2
  left_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [extendLastWord]
  right_inv p := by
    rcases p with ⟨u, v⟩
    apply Prod.ext
    · funext i
      simp [extendLastWord]
    · funext i
      cases i
      simp [extendLastWord]

theorem extendLastWord_weight {n : ℕ} (b : ℝ) (u : Fin n → Bool) (v : Unit → Bool) :
    weight b (extendLastWord u v) = weight b u * weight b v := by
  simp [weight, Fin.prod_univ_castSucc, extendLastWord]

theorem expectation_dropLast (b : ℝ) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    expectation b (fun w : Fin (n + 1) → Bool => f (fun i => w i.castSucc)) = expectation b f := by
  rw [expectation_split b (lastWordEquiv n) (extendLastWord_weight b)]
  simp [lastWordEquiv, extendLastWord, expectation_const]

/-- The second lower word of a candidate pair has precisely the lower
product law; both the first word and the second top coin are integrated out. -/
theorem expectation_secondLower (b : ℝ) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    expectation b (fun w : Bool × Fin (n + 1) → Bool => f (fun i => w (true, i.castSucc))) =
      expectation b f := by
  rw [expectation_pairWord]
  simp only [pairWord, ↓reduceIte]
  rw [expectation_const]
  exact expectation_dropLast b n f

end
end SPLP.FiniteCoins

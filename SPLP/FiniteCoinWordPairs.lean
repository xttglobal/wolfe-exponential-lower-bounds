/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinLists

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

/-- Disintegrate a product-weight word into two independent subwords.
The weight factorization is proved by each concrete coordinate split. -/
theorem expectation_split {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (b : ℝ) (e : (ι → Bool) ≃ ((κ → Bool) × (μ → Bool)))
    (hw : ∀ u v, weight b (e.symm (u, v)) = weight b u * weight b v)
    (f : (ι → Bool) → ℝ) :
    expectation b f = expectation b (fun u => expectation b (fun v => f (e.symm (u, v)))) := by
  unfold expectation
  calc
    _ = ∑ p : (κ → Bool) × (μ → Bool), weight b (e.symm p) * f (e.symm p) :=
      (e.symm.sum_comp (fun w => weight b w * f w)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [hw, Finset.mul_sum, mul_assoc]

def pairWord {ι : Type} (u v : ι → Bool) : Bool × ι → Bool :=
  fun p => if p.1 then v p.2 else u p.2

def wordPairEquiv (ι : Type) : ((Bool × ι) → Bool) ≃ ((ι → Bool) × (ι → Bool)) where
  toFun w := (fun i => w (false, i), fun i => w (true, i))
  invFun p := pairWord p.1 p.2
  left_inv w := by
    funext p
    rcases p with ⟨t, i⟩
    cases t <;> rfl
  right_inv p := by cases p; rfl

theorem pairWord_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (u v : ι → Bool) : weight b (pairWord u v) = weight b u * weight b v := by
  unfold weight
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp [pairWord, mul_comm]

theorem expectation_pairWord {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (f : ((Bool × ι) → Bool) → ℝ) :
    expectation b f = expectation b (fun u => expectation b (fun v => f (pairWord u v))) :=
  expectation_split b (wordPairEquiv ι) (pairWord_weight b) f

end
end SPLP.FiniteCoins

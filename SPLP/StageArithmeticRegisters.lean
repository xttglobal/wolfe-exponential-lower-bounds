/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ArithmeticRegisters
import SPLP.ScalarEncoding

namespace SPLP.Encoding
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

abbrev StageArithmeticRegister (p : κ → EuclideanSpace ℝ ι) (A : Finset κ)
    (w : κ → ℝ) := ArithmeticRegister (StageScalar p A w) (Fintype.card ι+1)

/-- Both arithmetic results of each defined ratio test are covered. -/
theorem ratio_registers (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w z : κ → ℝ)
    (hz : AffineProjectionOn p A z) (i : κ) (hi : i ∈ A) (hne : w i-z i ≠ 0) :
    StageArithmeticRegister p A w (w i-z i) ∧
    StageArithmeticRegister p A w (w i/(w i-z i)) :=
  ⟨.difference (.warm i hi) (.projection z hz i hi), .read (.ratio z hz i hi hne)⟩

/-- The complement, both products and their sum in a coefficient update. -/
theorem mix_registers (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w z : κ → ℝ)
    (hz : AffineProjectionOn p A z) (θ : ℝ) (hθ : MaximalFeasibleStep A w z θ)
    (i : κ) (hi : i ∈ A) :
    StageArithmeticRegister p A w (1-θ) ∧
    StageArithmeticRegister p A w ((1-θ)*w i) ∧
    StageArithmeticRegister p A w (θ*z i) ∧
    StageArithmeticRegister p A w (mixWeights w z θ i) := by
  refine ⟨.complement (.step z hz θ hθ), .leftMix (.step z hz θ hθ) (.warm i hi),
    .product (.step z hz θ hθ) (.projection z hz i hi), ?_⟩
  exact .mix (.step z hz θ hθ) (.warm i hi) (.projection z hz i hi)

/-- Every intermediate point sum, including arbitrary summation orders. -/
theorem point_partial_register (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p)
    (A S : Finset κ) (hS : S ⊆ A) (w f : κ → ℝ)
    (hf : ∀ i ∈ S, StageScalar p A w (f i)) (r : ι) :
    StageArithmeticRegister p A w (∑ i ∈ S, f i*p i r) := by
  have hcard := (Lift.columns_independent _ (hp.subtype (↑S : Set κ))).fintype_card_le_finrank
  rw [finrank_euclideanSpace,Fintype.card_option] at hcard
  change Fintype.card S ≤ Fintype.card ι+1 at hcard
  rw [Fintype.card_coe] at hcard
  exact .dotPartial S hcard f (fun i => p i r) hf
    (fun i hi => .coordinate (.vertex i (hS hi)) r)

theorem inner_partial_register (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ)
    {x y : EuclideanSpace ℝ ι} (hx : StagePoint p A w x) (hy : StagePoint p A w y)
    (S : Finset ι) : StageArithmeticRegister p A w (∑ r ∈ S, x r*y r) :=
  .dotPartial S (S.card_le_univ.trans (Nat.le_succ _)) (fun r => x r) (fun r => y r)
    (fun r _ => .coordinate hx r) (fun r _ => .coordinate hy r)

end
end SPLP.Encoding

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteSumEncoding

namespace SPLP.Encoding
noncomputable section

/-- Arithmetic surrounding a minor projection. The inputs are semantic
scalars at that stage, not recursively generated arithmetic expressions.
The sum constructor covers every order of a dot product of length at most d. -/
inductive ArithmeticRegister (scalar : ℝ → Prop) (d : ℕ) : ℝ → Prop
  | read {x} (hx : scalar x) : ArithmeticRegister scalar d x
  | difference {x y} (hx : scalar x) (hy : scalar y) : ArithmeticRegister scalar d (x-y)
  | product {x y} (hx : scalar x) (hy : scalar y) : ArithmeticRegister scalar d (x*y)
  | complement {θ} (hθ : scalar θ) : ArithmeticRegister scalar d (1-θ)
  | leftMix {θ x} (hθ : scalar θ) (hx : scalar x) : ArithmeticRegister scalar d ((1-θ)*x)
  | mix {θ x y} (hθ : scalar θ) (hx : scalar x) (hy : scalar y) :
      ArithmeticRegister scalar d ((1-θ)*x+θ*y)
  | dotPartial {κ : Type} (S : Finset κ) (hS : S.card ≤ d) (f g : κ → ℝ)
      (hf : ∀ i ∈ S, scalar (f i)) (hg : ∀ i ∈ S, scalar (g i)) :
      ArithmeticRegister scalar d (∑ i ∈ S, f i*g i)

theorem ArithmeticRegister.fraction {scalar : ℝ → Prop} {d B : ℕ}
    (hb : ∀ x, scalar x → FractionBound x (2^B))
    {x : ℝ} (hx : ArithmeticRegister scalar d x) :
    FractionBound x (2^((d+4)*(2*B+2))) := by
  have h1 : FractionBound (1 : ℝ) (2^0) := by
    simpa using FractionBound.nat_two_pow 1 0 (by norm_num)
  cases hx with
  | read hx => exact (hb _ hx).mono_two_pow (by nlinarith)
  | difference hx hy => exact ((hb _ hx).sub_two_pow (hb _ hy)).mono_two_pow (by nlinarith)
  | product hx hy => exact ((hb _ hx).mul_two_pow (hb _ hy)).mono_two_pow (by nlinarith)
  | complement hθ => exact (h1.sub_two_pow (hb _ hθ)).mono_two_pow (by nlinarith)
  | leftMix hθ hx =>
    exact ((h1.sub_two_pow (hb _ hθ)).mul_two_pow (hb _ hx)).mono_two_pow (by nlinarith)
  | mix hθ hx hy =>
    exact (((h1.sub_two_pow (hb _ hθ)).mul_two_pow (hb _ hx)).add_two_pow
      ((hb _ hθ).mul_two_pow (hb _ hy))).mono_two_pow (by nlinarith)
  | dotPartial S hS f g hf hg =>
    apply (FractionBound.sum_two_pow S (fun i hi =>
      (hb _ (hf i hi)).mul_two_pow (hb _ (hg i hi)))).mono_two_pow
    nlinarith

end
end SPLP.Encoding

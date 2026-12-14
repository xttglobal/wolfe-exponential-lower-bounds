/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSExecution

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- A finite actual NNLS execution segment, with every completed support
and every complete minor-support path recorded. It can start at an already
completed state, allowing prefix, transition and replay segments to compose. -/
inductive NNLSTrace (p : κ → E) (b : E) :
    Finset κ → (κ → ℝ) → Finset κ → (κ → ℝ) → List (Finset κ) → List (List (Finset κ)) → Prop
  | nil {A w} : NNLSTrace p b A w A w [] []
  | step {A w B u C v path supports paths}
      (major : NNLSMajorStep p b A w B u path)
      (next : NNLSTrace p b B u C v supports paths) :
      NNLSTrace p b A w C v (B::supports) (path::paths)

theorem NNLSTrace.length_eq {p : κ → E} {b : E} {A B : Finset κ} {w u : κ → ℝ}
    {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths) : supports.length=paths.length := by
  induction run with
  | nil => rfl
  | step _ _ ih => simpa using ih

/-- Concatenation preserves the exact intermediate coefficients and all
recorded minor paths. No extra optimization or restarting step occurs. -/
theorem NNLSTrace.append {p : κ → E} {b : E} {A B C : Finset κ} {w u v : κ → ℝ}
    {supports₁ supports₂ : List (Finset κ)} {paths₁ paths₂ : List (List (Finset κ))}
    (first : NNLSTrace p b A w B u supports₁ paths₁)
    (second : NNLSTrace p b B u C v supports₂ paths₂) :
    NNLSTrace p b A w C v (supports₁++supports₂) (paths₁++paths₂) := by
  induction first with
  | nil => exact second
  | step h _ ih => exact .step h (ih second)

end
end SPLP

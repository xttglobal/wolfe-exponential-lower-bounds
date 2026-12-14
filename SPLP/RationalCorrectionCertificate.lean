/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalProjectionCertificate
import SPLP.StrictCorrectionCertificate

namespace SPLP.RationalCertificate
noncomputable section
variable {d ι : Type} [Fintype d] [DecidableEq ι]

/-- The numerical correction trace lives entirely over the rationals.
It permits any number of unique-zero deletions before acceptance. -/
inductive Correction (p : ι → d → ℚ) :
    Finset ι → (ι → ℚ) → Finset ι → (ι → ℚ) → ℕ → Prop
  | accept {A w z} (projection : Projection p A z) (positive : ∀ i ∈ A, 0 < z i) :
      Correction p A w A z 1
  | delete {A w z θ a B u n} (projection : Projection p A z)
      (mem : a ∈ A) (nonpositive : z a ≤ 0) (descending : z a < w a)
      (lower : 0 ≤ θ) (upper : θ ≤ 1) (zero : mix w z θ a = 0)
      (positive : ∀ i ∈ A, i ≠ a → 0 < mix w z θ i)
      (next : Correction p (A \ {a}) (mix w z θ) B u n) :
      Correction p A w B u (n + 1)

/-- Explicit rational warm vectors need only agree on the active support.
This keeps generated traces from expanding all earlier mixing expressions. -/
theorem Correction.warm_congr {p : ι → d → ℚ} {A B : Finset ι}
    {w u : ι → ℚ} {n : ℕ} (h : Correction p A w B u n)
    (w' : ι → ℚ) (hw : ∀ i ∈ A, w' i = w i) : Correction p A w' B u n := by
  induction h generalizing w' with
  | accept hz hp => exact .accept hz hp
  | @delete A w z θ a B u n hz ha hbad hd ht0 ht1 hzero hpos next ih =>
    have hm : ∀ i ∈ A, mix w' z θ i = mix w z θ i := by
      intro i hi
      simp only [mix, hw i hi]
    exact .delete hz ha hbad (by rw [hw a ha]; exact hd) ht0 ht1
      (by rw [hm a ha]; exact hzero)
      (fun i hi hne => by rw [hm i hi]; exact hpos i hi hne)
      (ih _ (fun i hi => hm i (Finset.sdiff_subset hi)))

theorem Correction.real {p : ι → d → ℚ} {A B : Finset ι} {w u : ι → ℚ} {n : ℕ}
    (h : Correction p A w B u n) :
    StrictCorrectionCertificate (fun i => vector (p i)) A (fun i => (w i : ℝ))
      B (fun i => (u i : ℝ)) n := by
  induction h with
  | accept hz hp =>
    exact .accept hz.real (fun i hi => by exact_mod_cast hp i hi)
  | @delete A w z θ a B u n hz ha hbad hd ht0 ht1 hzero hpos next ih =>
    have hcast (i : ι) : (mix w z θ i : ℝ) =
        mixWeights (fun i => (w i : ℝ)) (fun i => (z i : ℝ)) (θ : ℝ) i :=
      congrFun (cast_mix w z θ) i
    refine .delete (θ := (θ : ℝ)) hz.real ha (by exact_mod_cast hbad) (by exact_mod_cast hd)
      (by exact_mod_cast ht0) (by exact_mod_cast ht1) ?_ ?_ ?_
    · rw [← hcast]
      exact_mod_cast hzero
    · intro i hi hne
      rw [← hcast]
      exact_mod_cast hpos i hi hne
    · simpa only [cast_mix] using ih

end
end SPLP.RationalCertificate

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarRatio
import SPLP.CounterMinorCycle

/-! The exact feasible star correction step. A positive projective change
of the segment parameter preserves the unique deleted support. -/

namespace SPLP.Star
noncomputable section
variable {ι : Type} [DecidableEq ι]

def scaledWeights (s : ℝ) (a : ι) (w : ι → ℝ) (i : ι) : ℝ :=
  s * w i + if i = a then 1 - s else 0

def scaledStep (s t θ : ℝ) : ℝ := s * θ / (s * θ + t * (1 - θ))

theorem scaledStep_bounds {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hθ : 0 < θ ∧ θ < 1) : 0 < scaledStep s t θ ∧ scaledStep s t θ < 1 := by
  have hn : 0 < s * θ := mul_pos hs hθ.1
  have hp : 0 < t * (1 - θ) := mul_pos ht (by linarith [hθ.2])
  have hd : 0 < s * θ + t * (1 - θ) := by linarith
  exact ⟨div_pos hn hd, (div_lt_one hd).mpr (by linarith)⟩

theorem scaled_mix_away {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hθ : 0 < θ ∧ θ < 1) (a : ι) (w z : ι → ℝ) {i : ι} (hi : i ≠ a) :
    mixWeights (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) i =
      (s * t / (s * θ + t * (1 - θ))) * mixWeights w z θ i := by
  have hd : s * θ + t * (1 - θ) ≠ 0 := ne_of_gt (by
    have h1 := mul_pos hs hθ.1
    have h2 := mul_pos ht (sub_pos.mpr hθ.2)
    linarith)
  simp only [mixWeights, scaledWeights, if_neg hi, add_zero, scaledStep]
  field_simp
  ring

/-- Transfer a certified unique-zero box step to the actual star warm and
projected vectors, with an exact new parameter and both deletion conventions. -/
theorem scaled_correction_step {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hθ : 0 < θ ∧ θ < 1) (A : Finset ι) (a q : ι) (w z : ι → ℝ)
    (hq : q ∈ A) (hqa : q ≠ a)
    (hfeasible : ∀ i ∈ A, 0 ≤ mixWeights w z θ i)
    (hzero : ∀ i ∈ A, mixWeights w z θ i = 0 ↔ i = q)
    (hwq : 0 < w q) (hzq : z q < 0)
    (hwa : 0 < scaledWeights s a w a) (hza : 0 < scaledWeights t a z a) :
    MaximalFeasibleStep A (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) ∧
    (∀ i ∈ A, mixWeights (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) i = 0 ↔ i = q) := by
  have hα := scaledStep_bounds hs ht hθ
  have hden : 0 < s * θ + t * (1 - θ) := add_pos (mul_pos hs hθ.1) (mul_pos ht (sub_pos.mpr hθ.2))
  have hf : 0 < s * t / (s * θ + t * (1 - θ)) := div_pos (mul_pos hs ht) hden
  have ha : 0 < mixWeights (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) a := by
    unfold mixWeights
    exact add_pos (mul_pos (sub_pos.mpr hα.2) hwa) (mul_pos hα.1 hza)
  have hfeas (i : ι) (hi : i ∈ A) :
      0 ≤ mixWeights (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) i := by
    by_cases hia : i = a
    · subst i
      exact ha.le
    · rw [scaled_mix_away hs ht hθ a w z hia]
      exact mul_nonneg hf.le (hfeasible i hi)
  have hzeros (i : ι) (hi : i ∈ A) :
      mixWeights (scaledWeights s a w) (scaledWeights t a z) (scaledStep s t θ) i = 0 ↔ i = q := by
    by_cases hia : i = a
    · subst i
      exact iff_of_false (ne_of_gt ha) hqa.symm
    · rw [scaled_mix_away hs ht hθ a w z hia, mul_eq_zero]
      simp only [hf.ne', false_or, hzero i hi]
  refine ⟨⟨hα.1.le, hα.2.le, hfeas, ?_⟩, hzeros⟩
  intro β _ _ hβ
  have hb := hβ q hq
  have hz := (hzeros q hq).mpr rfl
  have hW : 0 < scaledWeights s a w q := by simpa [scaledWeights, hqa] using mul_pos hs hwq
  have hZ : scaledWeights t a z q < 0 := by
    simpa [scaledWeights, hqa] using mul_neg_of_pos_of_neg ht hzq
  dsimp [mixWeights] at hb hz
  by_contra hle
  have hdiff : 0 < β - scaledStep s t θ := by linarith
  have hnegative := mul_neg_of_pos_of_neg hdiff (show scaledWeights t a z q - scaledWeights s a w q < 0 by linarith)
  nlinarith

end
end SPLP.Star

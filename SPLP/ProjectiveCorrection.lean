/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection

namespace SPLP.Projective
noncomputable section

def weights {κ : Type} (s : ℝ) (w : κ → ℝ) : κ → ℝ := fun i => s * w i

def denominator (s t θ : ℝ) : ℝ := s * θ + t * (1 - θ)

def step (s t θ : ℝ) : ℝ := s * θ / denominator s t θ

def factor (s t θ : ℝ) : ℝ := s * t / denominator s t θ

theorem denominator_pos {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    0 < denominator s t θ := by
  have hnon : 0 ≤ t * (1 - θ) := mul_nonneg ht.le (sub_nonneg.mpr hθ.2)
  by_cases hzero : θ = 0
  · simp [denominator, hzero, ht]
  · have hp := mul_pos hs (lt_of_le_of_ne hθ.1 (Ne.symm hzero))
    unfold denominator
    linarith

theorem step_mem {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    step s t θ ∈ Set.Icc 0 1 := by
  have hd := denominator_pos hs ht hθ
  refine ⟨div_nonneg (mul_nonneg hs.le hθ.1) hd.le, ?_⟩
  apply (div_le_one hd).mpr
  have hh := mul_nonneg ht.le (sub_nonneg.mpr hθ.2)
  unfold denominator
  linarith

theorem factor_pos {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    0 < factor s t θ := div_pos (mul_pos hs ht) (denominator_pos hs ht hθ)

theorem step_le_iff {s t θ τ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hθ : θ ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1) :
    step s t θ ≤ step s t τ ↔ θ ≤ τ := by
  rw [step, step, div_le_div_iff₀ (denominator_pos hs ht hθ) (denominator_pos hs ht hτ)]
  have he : s * τ * denominator s t θ - s * θ * denominator s t τ = s * t * (τ - θ) := by
    unfold denominator
    ring
  rw [← sub_nonneg, he, mul_nonneg_iff_of_pos_left (mul_pos hs ht), sub_nonneg]

theorem step_inverse {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    step t s (step s t θ) = θ := by
  have hd := (denominator_pos hs ht hθ).ne'
  apply (div_eq_iff (denominator_pos ht hs (step_mem hs ht hθ)).ne').mpr
  change t * step s t θ = θ * denominator t s (step s t θ)
  unfold step denominator
  unfold denominator at hd
  field_simp
  ring

/-- The projective segment identity holds on the entire closed interval,
including zero-length and full steps. Every coefficient has the same positive
factor, so all zero ties and the complete feasible interval are preserved. -/
theorem mix_identity {κ : Type} (w z : κ → ℝ) {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    mixWeights (weights s w) (weights t z) (step s t θ) = weights (factor s t θ) (mixWeights w z θ) := by
  have hd := (denominator_pos hs ht hθ).ne'
  funext i
  unfold mixWeights weights step factor
  field_simp
  unfold denominator
  ring

theorem feasible_iff {κ : Type} (A : Finset κ) (w z : κ → ℝ) {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    (∀ i ∈ A, 0 ≤ mixWeights (weights s w) (weights t z) (step s t θ) i) ↔
      ∀ i ∈ A, 0 ≤ mixWeights w z θ i := by
  rw [mix_identity w z hs ht hθ]
  simp only [weights, mul_nonneg_iff_of_pos_left (factor_pos hs ht hθ)]

theorem maximal_step {κ : Type} [DecidableEq κ] {A : Finset κ} {w z : κ → ℝ} {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h : MaximalFeasibleStep A w z θ) :
    MaximalFeasibleStep A (weights s w) (weights t z) (step s t θ) := by
  have hθ : θ ∈ Set.Icc 0 1 := ⟨h.1, h.2.1⟩
  have hm := step_mem hs ht hθ
  refine ⟨hm.1, hm.2, (feasible_iff A w z hs ht hθ).mpr h.2.2.1, ?_⟩
  intro β hβ0 hβ1 hfeas
  have hβ : β ∈ Set.Icc 0 1 := ⟨hβ0, hβ1⟩
  have hτ := step_mem ht hs hβ
  have hback : step s t (step t s β) = β := step_inverse ht hs hβ
  have hf : ∀ i ∈ A, 0 ≤ mixWeights w z (step t s β) i := by
    apply (feasible_iff A w z hs ht hτ).mp
    simpa only [hback] using hfeas
  have hle := h.2.2.2 _ hτ.1 hτ.2 hf
  have hout := (step_le_iff hs ht hτ hθ).mpr hle
  simpa only [hback] using hout

theorem maximal_step_iff {κ : Type} [DecidableEq κ] {A : Finset κ} {w z : κ → ℝ} {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    MaximalFeasibleStep A (weights s w) (weights t z) (step s t θ) ↔ MaximalFeasibleStep A w z θ := by
  refine ⟨?_, maximal_step hs ht⟩
  intro h
  refine ⟨hθ.1, hθ.2, (feasible_iff A w z hs ht hθ).mp h.2.2.1, ?_⟩
  intro τ hτ0 hτ1 hfeas
  have hτ : τ ∈ Set.Icc 0 1 := ⟨hτ0, hτ1⟩
  have htau := step_mem hs ht hτ
  have hm := h.2.2.2 _ htau.1 htau.2 ((feasible_iff A w z hs ht hτ).mpr hfeas)
  exact (step_le_iff hs ht hτ hθ).mp hm

theorem zero_iff {κ : Type} (w z : κ → ℝ) {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) (i : κ) :
    mixWeights (weights s w) (weights t z) (step s t θ) i = 0 ↔ mixWeights w z θ i = 0 := by
  rw [mix_identity w z hs ht hθ]
  simp only [weights, mul_eq_zero, (factor_pos hs ht hθ).ne', false_or]

theorem allowedDeletion_iff {κ : Type} [DecidableEq κ] (A D : Finset κ) (w z : κ → ℝ) {s t θ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hθ : θ ∈ Set.Icc 0 1) :
    AllowedDeletion A (mixWeights (weights s w) (weights t z) (step s t θ)) D ↔
      AllowedDeletion A (mixWeights w z θ) D := by
  have he : A.filter (fun i => mixWeights (weights s w) (weights t z) (step s t θ) i = 0) =
      A.filter (fun i => mixWeights w z θ i = 0) := by
    ext i
    simp only [Finset.mem_filter, zero_iff w z hs ht hθ]
  simp only [AllowedDeletion, he]

end
end SPLP.Projective

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorGeometry

namespace SPLP.Anchor
noncomputable section
variable {κ : Type} [DecidableEq κ]

theorem weights_recover (R : ℝ) (A : Finset κ) (u : Option κ → ℝ)
    (hR : R ≠ 0) (hs : ∑ i ∈ support A, u i = 1) :
    weights R A (fun i => R * u (some i)) = u := by
  funext i
  cases i with
  | none =>
    rw [sum_support] at hs
    simp only [weights, ← Finset.mul_sum, mul_div_cancel_left₀ _ hR]
    linarith
  | some i => simp [weights, mul_div_cancel_left₀, hR]

omit [DecidableEq κ] in
theorem mix_identity (R : ℝ) (A : Finset κ) (w z : κ → ℝ) (θ : ℝ) :
    mixWeights (weights R A w) (weights R A z) θ = weights R A (mixWeights w z θ) := by
  funext i
  cases i with
  | none => rw [weights, mixWeights_sum]; simp only [mixWeights, weights]; ring
  | some i => simp only [mixWeights, weights]; ring

omit [DecidableEq κ] in
theorem mixed_anchor_pos (R : ℝ) (A : Finset κ) (w z : κ → ℝ)
    (hw : 0 < weights R A w none) (hz : 0 < weights R A z none)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) : 0 < weights R A (mixWeights w z θ) none := by
  rw [← mix_identity]
  change 0 < (1-θ) * weights R A w none + θ * weights R A z none
  have ha := mul_nonneg (sub_nonneg.mpr hθ.2) hw.le
  have hb := mul_nonneg hθ.1 hz.le
  by_cases ht : θ = 0
  · simp [ht, hw]
  · have hh := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm ht)) hz
    linarith

theorem feasible_iff {R : ℝ} (hR : 0 < R) (A : Finset κ) (w z : κ → ℝ)
    (hw : 0 < weights R A w none) (hz : 0 < weights R A z none)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (∀ i ∈ support A, 0 ≤ mixWeights (weights R A w) (weights R A z) θ i) ↔
      ∀ i ∈ A, 0 ≤ mixWeights w z θ i := by
  rw [mix_identity]
  constructor
  · intro h i hi
    have hh := h (some i) ((some_mem A i).mpr hi)
    change 0 ≤ mixWeights w z θ i / R at hh
    exact (div_nonneg_iff.mp hh).elim (fun h => h.1)
      (fun h => False.elim ((not_le.mpr hR) h.2))
  · intro h i hi
    cases i with
    | none => exact (mixed_anchor_pos R A w z hw hz hθ).le
    | some i => exact div_nonneg (h i ((some_mem A i).mp hi)) hR.le

theorem maximal_step_iff {R : ℝ} (hR : 0 < R) (A : Finset κ) (w z : κ → ℝ)
    (hw : 0 < weights R A w none) (hz : 0 < weights R A z none) (θ : ℝ) :
    MaximalFeasibleStep (support A) (weights R A w) (weights R A z) θ ↔
      MaximalFeasibleStep A w z θ := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, (feasible_iff hR A w z hw hz ⟨h.1,h.2.1⟩).mp h.2.2.1, ?_⟩
    intro t ht0 ht1 hf
    exact h.2.2.2 t ht0 ht1 ((feasible_iff hR A w z hw hz ⟨ht0,ht1⟩).mpr hf)
  · intro h
    refine ⟨h.1, h.2.1, (feasible_iff hR A w z hw hz ⟨h.1,h.2.1⟩).mpr h.2.2.1, ?_⟩
    intro t ht0 ht1 hf
    exact h.2.2.2 t ht0 ht1 ((feasible_iff hR A w z hw hz ⟨ht0,ht1⟩).mp hf)

def oldImage (D : Finset κ) : Finset (Option κ) := D.image some

theorem support_sdiff (A D : Finset κ) : support A \ oldImage D = support (A \ D) := by
  ext i
  cases i <;> simp [support, oldImage]

theorem zero_filter (R : ℝ) (hR : R ≠ 0) (A : Finset κ) (w : κ → ℝ)
    (hw : 0 < weights R A w none) :
    (support A).filter (fun i => weights R A w i = 0) = oldImage (A.filter (fun i => w i = 0)) := by
  ext i
  cases i with
  | none => simp [oldImage, hw.ne']
  | some i => simp [oldImage, weights, hR]

theorem allowedDeletion_image_iff (R : ℝ) (hR : R ≠ 0) (A D : Finset κ) (w : κ → ℝ)
    (hw : 0 < weights R A w none) :
    AllowedDeletion (support A) (weights R A w) (oldImage D) ↔ AllowedDeletion A w D := by
  simp only [AllowedDeletion, zero_filter R hR A w hw, oldImage, Finset.image_nonempty,
    Finset.image_subset_image_iff (Option.some_injective κ),
    Finset.card_image_of_injective _ (Option.some_injective κ),
    Finset.image_inj (Option.some_injective κ)]

theorem allowedDeletion_old (R : ℝ) (hR : R ≠ 0) (A : Finset κ) (w : κ → ℝ)
    (hw : 0 < weights R A w none) {D : Finset (Option κ)}
    (hD : AllowedDeletion (support A) (weights R A w) D) :
    ∃ d : Finset κ, D = oldImage d ∧ AllowedDeletion A w d := by
  have hd := hD.2.1
  rw [zero_filter R hR A w hw] at hd
  obtain ⟨d, _, he⟩ := Finset.subset_image_iff.mp hd
  refine ⟨d, he.symm, ?_⟩
  apply (allowedDeletion_image_iff R hR A d w hw).mp
  simpa only [oldImage, he] using hD

theorem weights_sdiff (R : ℝ) {A D : Finset κ} {w : κ → ℝ}
    (hD : AllowedDeletion A w D) : weights R (A \ D) w = weights R A w := by
  funext i
  cases i with
  | none => simp only [weights, hD.sum_sdiff]
  | some i => rfl

omit [DecidableEq κ] in
/-- Uniform coefficient bounds propagate through closed ratio segments,
including zero and full steps. -/
theorem mix_abs_bound (A : Finset κ) (w z : κ → ℝ) (L : ℝ)
    (hw : ∀ i ∈ A, |w i| ≤ L) (hz : ∀ i ∈ A, |z i| ≤ L)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) : ∀ i ∈ A, |mixWeights w z θ i| ≤ L := by
  intro i hi
  have ha := (abs_le.mp (hw i hi))
  have hb := (abs_le.mp (hz i hi))
  have ht : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
  have h1 := mul_le_mul_of_nonneg_left ha.1 ht
  have h2 := mul_le_mul_of_nonneg_left ha.2 ht
  have h3 := mul_le_mul_of_nonneg_left hb.1 hθ.1
  have h4 := mul_le_mul_of_nonneg_left hb.2 hθ.1
  rw [abs_le]
  unfold mixWeights
  constructor <;> nlinarith

omit [DecidableEq κ] in
/-- The manuscript radius leaves strictly more than half the mass on the
anchor, even when some of the bounded projection coefficients are negative. -/
theorem anchor_half {R L : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hR : R = 2 * (1 + n * L)) (A : Finset κ) (hA : A.card ≤ n)
    (w : κ → ℝ) (hw : ∀ i ∈ A, |w i| ≤ L) : 1/2 < weights R A w none := by
  have hn : (A.card : ℝ) ≤ n := by exact_mod_cast hA
  have hs : (∑ i ∈ A, w i) ≤ (n : ℝ) * L := by
    calc
      _ ≤ ∑ _i ∈ A, L := Finset.sum_le_sum (fun i hi => (le_abs_self _).trans (hw i hi))
      _ = (A.card : ℝ) * L := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn hL
  have hRpos : 0 < R := by rw [hR]; positivity
  have hsum : (∑ i ∈ A, w i) / R < 1/2 := by
    apply (div_lt_iff₀ hRpos).mpr
    rw [hR]
    linarith
  change 1/2 < 1 - (∑ i ∈ A, w i) / R
  linarith

end
end SPLP.Anchor

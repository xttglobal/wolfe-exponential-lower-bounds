/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.EncodingBits
import SPLP.WolfeCorrection

namespace SPLP
noncomputable section

/-- The maximal feasible step is either the endpoint or one of the exact
coordinate ratios. This follows from the optimization definition of the
step, including degenerate zero coefficients. -/
theorem MaximalFeasibleStep.eq_one_or_ratio {κ : Type} [DecidableEq κ]
    {A : Finset κ} {w z : κ → ℝ} {θ : ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i) (h : MaximalFeasibleStep A w z θ) :
    θ = 1 ∨ ∃ i ∈ A, z i < w i ∧ θ = w i / (w i - z i) := by
  classical
  let T : Finset ℝ := insert 1 ((A.filter (fun i => z i < w i)).image (fun i => w i / (w i - z i)))
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let t := T.min' hT
  have ht : ∀ a ∈ T, t ≤ a := fun a ha => Finset.min'_le T a ha
  have hθ : θ ≤ t := by
    apply Finset.le_min'
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h.2.1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hiA, hiz⟩ := Finset.mem_filter.mp hi
      apply (le_div_iff₀ (sub_pos.mpr hiz)).mpr
      have hh := h.2.2.1 i hiA
      dsimp [mixWeights] at hh
      nlinarith
  have ht0 : 0 ≤ t := h.1.trans hθ
  have ht1 : t ≤ 1 := ht 1 (Finset.mem_insert_self _ _)
  have hfeas : ∀ i ∈ A, 0 ≤ mixWeights w z t i := by
    intro i hi
    by_cases hiz : z i < w i
    · have hratio := ht (w i / (w i - z i)) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hiz⟩, rfl⟩))
      have hmul := (le_div_iff₀ (sub_pos.mpr hiz)).mp hratio
      dsimp [mixWeights]
      nlinarith
    · have hmul := mul_nonneg ht0 (sub_nonneg.mpr (le_of_not_gt hiz))
      have hwi := hw i hi
      dsimp [mixWeights]
      nlinarith
  have heq : θ = t := le_antisymm hθ (h.2.2.2 t ht0 ht1 hfeas)
  have hmem : t ∈ T := Finset.min'_mem T hT
  rcases Finset.mem_insert.mp hmem with h1 | hmem
  · exact Or.inl (heq.trans h1)
  · obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp hmem
    exact Or.inr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, heq.trans hit.symm⟩

namespace Encoding

def CommonFractionBoundOn {κ : Type} (A : Finset κ) (w : κ → ℝ) (H : ℕ) : Prop :=
  CommonFractionBound (fun i : A => w i.val) H

theorem CommonFractionBound.comp {κ ν : Type} {w : κ → ℝ} {H : ℕ}
    (hw : CommonFractionBound w H) (f : ν → κ) : CommonFractionBound (w ∘ f) H := by
  obtain ⟨a, d, hd, hdH, ha⟩ := hw
  exact ⟨a ∘ f, d, hd, hdH, fun i => ha (f i)⟩

theorem CommonFractionBoundOn.coordinate {κ : Type} {A : Finset κ} {w : κ → ℝ} {H : ℕ}
    (hw : CommonFractionBoundOn A w H) {i : κ} (hi : i ∈ A) : FractionBound (w i) H :=
  CommonFractionBound.coordinate hw ⟨i, hi⟩

theorem CommonFractionBoundOn.mono_set {κ : Type} {A B : Finset κ} {w : κ → ℝ} {H : ℕ}
    (hw : CommonFractionBoundOn A w H) (hBA : B ⊆ A) : CommonFractionBoundOn B w H :=
  hw.comp (fun i : B => (⟨i.val, hBA i.property⟩ : A))

theorem projectionBound_pos {d H : ℕ} (hH : 1 ≤ H) : 1 ≤ projectionBound d H := by
  unfold projectionBound minorBound
  have hH0 : 0 < H := by omega
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem projection_on_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {z : κ → ℝ} {H : ℕ}
    (hH : 1 ≤ H) (hint : ∀ j ∈ A, IntegerVectorBound (p j) H)
    (hp : AffineIndependent ℝ (fun i : A => p i.val)) (hz : AffineProjectionOn p A z) :
    CommonFractionBoundOn A z (projectionBound (Fintype.card ι) H) ∧
    CommonFractionBound (fun i => weightedPoint p A z i) (projectionBound (Fintype.card ι) H) := by
  have hr : Set.range (fun i : A => p i.val) = maintainedSet p A := by
    ext x
    simp [maintainedSet]
  have hs : (∑ i : A, z i.val) = 1 := by
    have hs := hz.1
    rw [← Finset.sum_attach, Finset.attach_eq_univ] at hs
    exact hs
  have hw : (∑ i : A, z i.val • p i.val) = weightedPoint p A z := by
    unfold weightedPoint
    conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  exact affine_projection_of_integer_vertices (fun i : A => p i.val) H hH
    (fun i => hint i.val i.property) hp (fun i : A => z i.val) hs hw (by simpa only [hr] using hz.2)

theorem maximal_step_encoding {κ : Type} [DecidableEq κ]
    {A : Finset κ} {w z : κ → ℝ} {θ : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hw : CommonFractionBoundOn A w R) (hz : CommonFractionBoundOn A z R)
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hθ : MaximalFeasibleStep A w z θ) :
    FractionBound θ (2 * R ^ 2) ∧ CommonFractionBoundOn A (mixWeights w z θ) (6 * R ^ 4) := by
  have ht : FractionBound θ (2 * R ^ 2) := by
    rcases hθ.eq_one_or_ratio hw0 with rfl | ⟨i, hi, hiz, rfl⟩
    · convert FractionBound.integer (1 : ℤ) (H := 2 * R ^ 2) (by nlinarith) (by simp; nlinarith) using 1
      norm_num
    · exact (hw.coordinate hi).ratio (hz.coordinate hi) (sub_pos.mpr hiz).ne'
  refine ⟨ht, ?_⟩
  have hh := hw.mix hz ht
  have he : 3 * (2 * R ^ 2) * R * R = 6 * R ^ 4 := by ring
  simpa only [he, CommonFractionBoundOn, mixWeights] using hh

theorem CommonFractionBoundOn.zero_extend {κ : Type} [DecidableEq κ]
    {A : Finset κ} {w : κ → ℝ} {R : ℕ}
    (hw : CommonFractionBoundOn A w R) (hzero : ∀ i ∉ A, w i = 0) :
    CommonFractionBound w R := by
  obtain ⟨a, d, hd, hdR, ha⟩ := hw
  refine ⟨fun i => if hi : i ∈ A then a ⟨i, hi⟩ else 0, d, hd, hdR, ?_⟩
  intro i
  by_cases hi : i ∈ A
  · simpa only [dif_pos hi] using ha ⟨i, hi⟩
  · simp [hi, hzero i hi]

/-- At the start of a major cycle, the old affine minimum has the uniform
height bound on every finite listing, after adjoining the new zero weight.
Only nonzero coefficients need to belong to the old affine space. -/
theorem warm_encoding {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {w : κ → ℝ} {C : Set (EuclideanSpace ℝ ι)}
    {y : EuclideanSpace ℝ ι} {H : ℕ}
    (hH : 1 ≤ H) (hint : ∀ i, IntegerVectorBound (p i) H) (hp : AffineIndependent ℝ p)
    (hs : ∑ i, w i = 1) (hw : weightedPoint p Finset.univ w = y)
    (hC : ∀ i, w i ≠ 0 → p i ∈ C)
    (hmin : ∀ v ∈ affineSpan ℝ C, ‖y‖ ≤ ‖v‖) :
    CommonFractionBound w (projectionBound (Fintype.card ι) H) := by
  classical
  let A := Finset.univ.filter (fun i => w i ≠ 0)
  have hz : ∀ i ∉ A, w i = 0 := by simp [A]
  have hsum : (∑ i ∈ A, w i) = 1 := by
    change (∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i) = 1
    rw [Finset.sum_filter]
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [hi]
  have hpoint : weightedPoint p A w = y := by
    rw [← hw]
    unfold weightedPoint
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    rw [hz i hi, zero_smul]
  have hsub : maintainedSet p A ⊆ C := by
    rintro v ⟨i, hi, rfl⟩
    exact hC i (Finset.mem_filter.mp hi).2
  have hproj : AffineProjectionOn p A w := ⟨hsum, by
    rw [hpoint]
    exact fun v hv => hmin v (affineSpan_mono ℝ hsub hv)⟩
  have h := projection_on_encoding hH (fun i _ => hint i) (hp.subtype (↑A : Set κ)) hproj
  exact h.1.zero_extend hz

theorem weightedPoint_encoding {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {H K : ℕ}
    (hA : A.Nonempty) (hH : 1 ≤ H) (hint : ∀ i ∈ A, IntegerVectorBound (p i) H)
    (hw : CommonFractionBoundOn A w K) :
    CommonFractionBound (fun i => weightedPoint p A w i) (A.card * H * K) := by
  letI : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let M : ι → A → ℤ := fun i j => (hint j.val j.property).choose i
  have hh := hw.linearImage M hH (fun i j => ((hint j.val j.property).choose_spec i).1)
  have heq : (fun i => ∑ j : A, (M i j : ℝ) * w j.val) = fun i => weightedPoint p A w i := by
    funext i
    unfold weightedPoint
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (M i j : ℝ) = p j.val i from ((hint j.val j.property).choose_spec i).2]
    ring
  simpa only [heq, Fintype.card_coe] using hh

end Encoding
end
end SPLP

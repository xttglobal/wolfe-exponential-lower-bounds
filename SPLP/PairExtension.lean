/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ProjectiveCorrection
import SPLP.CorrectionPath

namespace SPLP.PairExtension
noncomputable section
variable {κ : Type} [DecidableEq κ]

/-- Append a symmetric pair to a maintained old support. -/
def support (A : Finset κ) : Finset (Option (Option κ)) :=
  insert none (insert (some none) (A.image fun i => some (some i)))

@[simp] theorem none_mem (A : Finset κ) : none∈support A := by simp [support]
@[simp] theorem pair_mem (A : Finset κ) : some none∈support A := by simp [support]
@[simp] theorem old_mem (A : Finset κ) (i : κ) : some (some i)∈support A ↔ i∈A := by simp [support]

theorem sum_support {M : Type} [AddCommMonoid M] (A : Finset κ) (f : Option (Option κ) → M) :
    (∑ i∈support A,f i)=f none+f (some none)+∑ i∈A,f (some (some i)) := by
  simp [support,Finset.sum_image,add_assoc]

def weights (ρ : ℝ) (w : κ → ℝ) : Option (Option κ) → ℝ
  | none => (1-ρ)/2
  | some none => (1-ρ)/2
  | some (some i) => ρ*w i

theorem weights_sum (A : Finset κ) (w : κ → ℝ) (hs : ∑ i∈A,w i=1) (ρ : ℝ) :
    ∑ i∈support A,weights ρ w i=1 := by
  rw [sum_support]
  simp only [weights,← Finset.mul_sum,hs]
  ring

omit [DecidableEq κ] in
theorem weights_pair_pos (w : κ → ℝ) {ρ : ℝ} (hρ : ρ<1) :
    0<weights ρ w none ∧ 0<weights ρ w (some none) := by
  change 0<(1-ρ)/2 ∧ 0<(1-ρ)/2
  constructor <;> linarith

/-- The sum of the old block after reparametrizing a segment is its
ordinary convex combination of endpoint masses. -/
theorem factor_convex {ρ σ θ : ℝ} (hρ : 0<ρ) (hσ : 0<σ) (hθ : θ∈Set.Icc 0 1) :
    Projective.factor ρ σ θ=(1-Projective.step ρ σ θ)*ρ+Projective.step ρ σ θ*σ := by
  have hd := (Projective.denominator_pos hρ hσ hθ).ne'
  unfold Projective.factor Projective.step
  field_simp
  unfold Projective.denominator
  ring

theorem factor_lt_one {ρ σ θ : ℝ} (hρ : ρ∈Set.Ioo 0 1) (hσ : σ∈Set.Ioo 0 1)
    (hθ : θ∈Set.Icc 0 1) : Projective.factor ρ σ θ<1 := by
  rw [factor_convex hρ.1 hσ.1 hθ]
  have ht := Projective.step_mem hρ.1 hσ.1 hθ
  have hmax : max ρ σ<1 := max_lt hρ.2 hσ.2
  have ha := mul_le_mul_of_nonneg_left (le_max_left ρ σ) (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_left (le_max_right ρ σ) ht.1
  nlinarith

omit [DecidableEq κ] in
/-- The pair remains equal and strictly positive along every ratio step;
the old block undergoes exactly the familiar projective normalization. -/
theorem mix_identity (w z : κ → ℝ) {ρ σ θ : ℝ}
    (hρ : 0<ρ) (hσ : 0<σ) (hθ : θ∈Set.Icc 0 1) :
    mixWeights (weights ρ w) (weights σ z) (Projective.step ρ σ θ)=
      weights (Projective.factor ρ σ θ) (mixWeights w z θ) := by
  funext i
  rcases i with _ | (_ | i)
  · simp only [mixWeights,weights]
    rw [factor_convex hρ hσ hθ]
    ring
  · simp only [mixWeights,weights]
    rw [factor_convex hρ hσ hθ]
    ring
  · exact congrFun (Projective.mix_identity w z hρ hσ hθ) i

theorem positive_iff (A : Finset κ) (w : κ → ℝ) {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1) :
    (∀ i∈support A,0<weights ρ w i) ↔ ∀ i∈A,0<w i := by
  constructor
  · intro h i hi
    exact (mul_pos_iff_of_pos_left hρ.1).mp (h (some (some i)) (by simpa using hi))
  · intro h i hi
    rcases i with _ | (_ | i)
    · exact (weights_pair_pos w hρ.2).1
    · exact (weights_pair_pos w hρ.2).2
    · exact mul_pos hρ.1 (h i (by simpa using hi))

theorem feasible_iff (A : Finset κ) (w z : κ → ℝ) {ρ σ θ : ℝ}
    (hρ : ρ∈Set.Ioo 0 1) (hσ : σ∈Set.Ioo 0 1) (hθ : θ∈Set.Icc 0 1) :
    (∀ i∈support A,0≤mixWeights (weights ρ w) (weights σ z) (Projective.step ρ σ θ) i) ↔
      ∀ i∈A,0≤mixWeights w z θ i := by
  rw [mix_identity w z hρ.1 hσ.1 hθ]
  have hf := Projective.factor_pos hρ.1 hσ.1 hθ
  have hpair := weights_pair_pos (mixWeights w z θ) (factor_lt_one hρ hσ hθ)
  constructor
  · intro h i hi
    exact (mul_nonneg_iff_of_pos_left hf).mp (h (some (some i)) (by simpa using hi))
  · intro h i hi
    rcases i with _ | (_ | i)
    · exact hpair.1.le
    · exact hpair.2.le
    · exact mul_nonneg hf.le (h i (by simpa using hi))

theorem maximal_step {A : Finset κ} {w z : κ → ℝ} {ρ σ θ : ℝ}
    (hρ : ρ∈Set.Ioo 0 1) (hσ : σ∈Set.Ioo 0 1) (h : MaximalFeasibleStep A w z θ) :
    MaximalFeasibleStep (support A) (weights ρ w) (weights σ z) (Projective.step ρ σ θ) := by
  have hθ : θ∈Set.Icc 0 1 := ⟨h.1,h.2.1⟩
  have ht := Projective.step_mem hρ.1 hσ.1 hθ
  refine ⟨ht.1,ht.2,(feasible_iff A w z hρ hσ hθ).mpr h.2.2.1,?_⟩
  intro β hβ0 hβ1 hfeas
  have hb : β∈Set.Icc 0 1 := ⟨hβ0,hβ1⟩
  have hτ := Projective.step_mem hσ.1 hρ.1 hb
  have he := Projective.step_inverse hσ.1 hρ.1 hb
  have hf : ∀ i∈A,0≤mixWeights w z (Projective.step σ ρ β) i := by
    apply (feasible_iff A w z hρ hσ hτ).mp
    simpa only [he] using hfeas
  have hh := (Projective.step_le_iff hρ.1 hσ.1 hτ hθ).mpr (h.2.2.2 _ hτ.1 hτ.2 hf)
  simpa only [he] using hh

end
end SPLP.PairExtension

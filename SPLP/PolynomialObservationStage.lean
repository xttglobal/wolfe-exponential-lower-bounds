/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ObservationEncoding

namespace SPLP.Encoding
noncomputable section

/-- Fixed polynomial in dimension, vertex height and affine projection bound.
The sum keeps each of the already proved component bounds visible. -/
def observationStagePolynomial (d H R : ℕ) : ℕ :=
  let W := 6*R^4
  R+W+(d+1)*H*W+2*W^2+6*W^4+(d+1)*H*(6*W^4)+H+1

def observationScalarPolynomial (d K : ℕ) : ℕ := K+d*K*K+2*(d*K*K)^2

theorem observationStagePolynomial_bounds (d H R : ℕ) :
    let W := 6*R^4
    let K := observationStagePolynomial d H R
    R ≤ K ∧ W ≤ K ∧ (d+1)*H*W ≤ K ∧ 2*W^2 ≤ K ∧
      6*W^4 ≤ K ∧ (d+1)*H*(6*W^4) ≤ K ∧ H ≤ K := by
  dsimp only [observationStagePolynomial]
  omega

theorem minor_stage_polynomial_encoding {d : ℕ} {κ : Type} [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ (Fin d)} {A B C : Finset κ}
    {w u v : κ → ℝ} {n H : ℕ} (hH : 1 ≤ H)
    (hint : ∀ i ∈ A, IntegerVectorBound (p i) H) (hp : AffineIndependent ℝ p)
    (hw : CommonFractionBoundOn A w (projectionBound d H))
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hn : n ≤ 2) (h : MinorStage p A w B u n C v) :
    StageEncoded p C v (observationStagePolynomial d H (projectionBound d H)) := by
  let R := projectionBound d H
  let W := 6*R^4
  have hb := observationStagePolynomial_bounds d H R
  have hv : CommonFractionBoundOn C v W := by
    simpa only [Fintype.card_fin] using minor_stage_warm_encoding hH hint hp
      (by simpa only [Fintype.card_fin] using hw) hw0 hn h
  have hintC : ∀ i ∈ C, IntegerVectorBound (p i) H := fun i hi => hint i (h.subset hi)
  have hcard : C.card ≤ d+1 := by
    have hh := (Lift.columns_independent _ (hp.subtype (↑C : Set κ))).fintype_card_le_finrank
    rw [finrank_euclideanSpace,Fintype.card_option,Fintype.card_fin] at hh
    change Fintype.card C ≤ d+1 at hh
    simpa only [Fintype.card_coe] using hh
  refine ⟨hv.mono hb.2.1, (weightedPoint_encoding h.nonempty hH hintC hv).mono ?_, ?_⟩
  · exact (Nat.mul_le_mul_right W (Nat.mul_le_mul_right H hcard)).trans hb.2.2.1
  · intro z hz
    have hze := projection_on_encoding hH hintC (hp.subtype (↑C : Set κ)) hz
    simp only [Fintype.card_fin] at hze
    have hRW : R ≤ W := by
      have hh := Nat.le_self_pow (by decide : 4 ≠ 0) R
      dsimp [W]
      omega
    have hzW : CommonFractionBoundOn C z W := hze.1.mono hRW
    refine ⟨hze.1.mono hb.1,hze.2.mono hb.1,?_,?_⟩
    · intro i hi hne
      exact ((hv.coordinate hi).ratio (hzW.coordinate hi) hne).mono hb.2.2.2.1
    · intro θ hθ
      have hW : 1 ≤ W := (projectionBound_pos hH).trans hRW
      have he := maximal_step_encoding hW hv hzW (h.nonneg hw0) hθ
      refine ⟨he.1.mono hb.2.2.2.1,he.2.mono hb.2.2.2.2.1,?_⟩
      exact (weightedPoint_encoding h.nonempty hH hintC he.2).mono
        ((Nat.mul_le_mul_right (6*W^4) (Nat.mul_le_mul_right H hcard)).trans hb.2.2.2.2.2.1)

theorem StageEncoded.scalar_polynomial {d K : ℕ} {κ : Type} [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ (Fin d)} {A : Finset κ} {w : κ → ℝ}
    (hd : 1 ≤ d) (h : StageEncoded p A w K)
    (hint : ∀ i ∈ A, CommonFractionBound (fun j => p i j) K)
    {x : ℝ} (hx : StageScalar p A w x) :
    FractionBound x (observationScalarPolynomial d K) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hK : K ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  have hdot : d*K*K ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  have hsub : 2*(d*K*K)^2 ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  cases hx with
  | warm i hi => exact (h.1.coordinate hi).mono hK
  | projection z hz i hi => exact ((h.2.2 z hz).1.coordinate hi).mono hK
  | ratio z hz i hi hne => exact ((h.2.2 z hz).2.2.1 i hi hne).mono hK
  | step z hz θ hθ => exact (((h.2.2 z hz).2.2.2 _ hθ).1).mono hK
  | mixed z hz θ hθ i hi => exact ((((h.2.2 z hz).2.2.2 θ hθ).2.1).coordinate hi).mono hK
  | coordinate hx i => exact ((h.point hint hx).coordinate i).mono hK
  | inner hx hy =>
    have he := (h.point hint hx).inner (h.point hint hy)
    simp only [Fintype.card_fin] at he
    exact he.mono hdot
  | residual hx hy =>
    rw [← real_inner_self_eq_norm_sq]
    have hx' := h.point hint hx
    have he := (hx'.inner (h.point hint hy)).sub (hx'.inner hx')
    simp only [Fintype.card_fin] at he
    exact he.mono (by simpa only [pow_two,Nat.mul_assoc] using hsub)

end
end SPLP.Encoding

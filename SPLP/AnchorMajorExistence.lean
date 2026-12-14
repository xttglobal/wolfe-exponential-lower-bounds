/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSCorrectionExistence
import SPLP.AnchorMajor

namespace SPLP.Anchor
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A nonterminal anchored stable state has a legal Wolfe major cycle
for the actual oracle's chosen vertex, including arbitrary entering ties. -/
theorem major_exists {p : κ → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    (hp : LinearIndependent ℝ p) {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (horacle : IsVertexLinopt (vertices p b R) oracle)
    {A : Finset κ} {w : κ → ℝ} (hw : LeastSquaresProjectionOn p b A w)
    (hpos : ∀ i ∈ A, 0 < w i)
    (himp : inner ℝ (oracle (weightedPoint p A w-b)) (weightedPoint p A w-b) < ‖weightedPoint p A w-b‖^2) :
    ∃ C y n, WolfeMajorCycle oracle (maintainedSet (vertices p b R) (support A))
      (weightedPoint p A w-b) C y n := by
  have hRp : 0 < R := by rw [hR]; positivity
  obtain ⟨j,hj⟩ := (horacle (weightedPoint p A w-b)).1
  have hmin := (horacle (weightedPoint p A w-b)).2
  rw [← hj] at hmin himp
  cases j with
  | none => exact False.elim (not_lt_of_ge (anchor_price hw).ge himp)
  | some i =>
    have hsel := (entering_iff hw hRp i).mp ⟨himp,hmin⟩
    have hi : i ∉ A := by
      intro hi
      have hn := normal_on hw i hi
      change nnlsGradient p b A w i = 0 at hn
      have hh := hsel.1
      rw [hn] at hh
      exact lt_irrefl _ hh
    have hfeas : ∀ j ∈ insert i A, 0 ≤ Function.update w i 0 j := by
      intro j hj
      by_cases he : j=i
      · subst j; simp
      · rw [Function.update_of_ne he]
        exact (hpos j ((Finset.mem_insert.mp hj).resolve_left he)).le
    obtain ⟨B,u,path,hcorr⟩ := nnls_correction_exists p b (insert i A) (Function.update w i 0) hfeas
    exact ⟨_,_,_,major_forward hp hL hR hproj hw hpos i hi hsel.1 hsel.2 hcorr hj.symm⟩

end
end SPLP.Anchor

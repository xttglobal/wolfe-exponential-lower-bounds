/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorRunForward

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Construct a compatible NNLS state sequence along every finite prefix
of an arbitrary Wolfe run. Each new state is obtained from its executed
major cycle, never from an assumed reference support list. -/
theorem run_prefix {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {N : ℕ} (run : WolfePrefix oracle (-b) N) (m : ℕ) (hm : m ≤ N) :
    ∃ (S : ℕ → Finset κ) (W : ℕ → κ → ℝ) (P : ℕ → List (Finset κ)),
      S 0 = ∅ ∧ W 0 = 0 ∧
      (∀ j < m, NNLSMajorStep p b (S j) (W j) (S (j+1)) (W (j+1)) (P j)) ∧
      (∀ j ≤ m, LeastSquaresProjectionOn p b (S j) (W j) ∧ (∀ i ∈ S j, 0 < W j i) ∧
        run.corral j = maintainedSet (vertices p b R) (support (S j)) ∧
        run.point j = weightedPoint p (S j) (W j)-b) ∧
      (∀ j < m, run.minorCount j = (P j).length) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => 0,fun _ => [],rfl,rfl,by omega,?_,by omega⟩
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    refine ⟨empty_projection p b 0,by simp,?_,?_⟩
    · simpa only [support,Finset.image_empty,Finset.insert_empty,maintainedSet,
        Finset.coe_singleton,Set.image_singleton,vertices] using run.initial_corral
    · simpa only [weightedPoint,Finset.sum_empty,zero_sub] using run.initial
  | succ m ih =>
    obtain ⟨S,W,P,hS,hW,hstep,hstate,hcount⟩ := ih (by omega)
    obtain ⟨hw,_,hC,hy⟩ := hstate m le_rfl
    have hs := run.step m (by omega)
    rw [hC,hy] at hs
    obtain ⟨B,u,path,hmajor,hlen,hB,hu⟩ := major_pullback hp hL hR hproj horacle hw hs
    let S' : ℕ → Finset κ := fun j => if j ≤ m then S j else B
    let W' : ℕ → κ → ℝ := fun j => if j ≤ m then W j else u
    let P' : ℕ → List (Finset κ) := fun j => if j < m then P j else path
    refine ⟨S',W',P',by simp [S',hS],by simp [W',hW],?_,?_,?_⟩
    · intro j hj
      by_cases hjm : j < m
      · have hjle : j ≤ m := hjm.le
        have hnext : j+1 ≤ m := by omega
        simpa only [S',W',P',if_pos hjle,if_pos hnext,if_pos hjm] using hstep j hjm
      · have he : j=m := by omega
        subst j
        simpa only [S',W',P',if_pos le_rfl,if_neg (Nat.lt_irrefl m),
          if_neg (show ¬m+1 ≤ m by omega)] using hmajor
    · intro j hj
      by_cases hjm : j ≤ m
      · simpa only [S',W',if_pos hjm] using hstate j hjm
      · have he : j=m+1 := by omega
        subst j
        simp only [S',W',if_neg hjm]
        exact ⟨hmajor.output_projection.1,hmajor.output_projection.2,hB,hu⟩
    · intro j hj
      by_cases hjm : j < m
      · simpa only [P',if_pos hjm] using hcount j hjm
      · have he : j=m := by omega
        subst j
        simpa only [P',if_neg (Nat.lt_irrefl m)] using hlen.symm

/-- Every completed Wolfe run pulls back to an actual completed NNLS run
of the same unrestricted duration. All completed points, supports and
per-major minor counts agree. The NNLS stopping test follows from the
actual Wolfe stopping test and the oracle's linear minimum property. -/
theorem run_pullback {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {N : ℕ} (run : WolfeRun oracle (-b) N) :
    ∃ nnls : NNLSRun p b N,
      (∀ m ≤ N, run.point m = weightedPoint p (nnls.support m) (nnls.weights m)-b) ∧
      (∀ m ≤ N, run.corral m = maintainedSet (vertices p b R) (support (nnls.support m))) ∧
      (∀ m < N, run.minorCount m = (nnls.minorPath m).length) := by
  have hRp : 0 < R := by rw [hR]; positivity
  obtain ⟨S,W,P,hS,hW,hstep,hstate,hcount⟩ := run_prefix hp hL hR hproj horacle run.toPrefix N le_rfl
  have hstop : ∀ i, 0 ≤ nnlsGradient p b (S N) (W N) i := by
    apply (stopping_iff (hstate N le_rfl).1 hRp).mp
    intro i
    have ht := run.terminal
    have ho := (horacle (run.point N)).2 i
    have hy : run.point N = weightedPoint p (S N) (W N)-b := (hstate N le_rfl).2.2.2
    rw [hy] at ht ho
    exact ht.trans ho
  let nnls : NNLSRun p b N := {
    support := S,weights := W,minorPath := P,initial_support := hS,initial_weights := hW,
    step := hstep,terminal := hstop }
  exact ⟨nnls,fun m hm => (hstate m hm).2.2.2,fun m hm => (hstate m hm).2.2.1,hcount⟩

end
end SPLP.Anchor

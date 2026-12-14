/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeFixedLabels
import SPLP.AnchorOracle

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vertex-returning linear minimization oracle, with no prescribed tie
breaking and no prescribed execution path. -/
def IsVertexLinopt (q : κ → E) (oracle : E → E) : Prop :=
  ∀ y, oracle y ∈ Set.range q ∧ ∀ i, inner ℝ (oracle y) y ≤ inner ℝ (q i) y

namespace Anchor
variable [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
theorem support_insert (A : Finset κ) (i : κ) : support (insert i A) = insert (some i) (support A) := by
  simp [support,Finset.insert_comm]

omit [Fintype κ] in
theorem weights_insert (R : ℝ) (A : Finset κ) (w : κ → ℝ) (i : κ) (hi : i ∉ A) :
    weights R (insert i A) (Function.update w i 0) = Function.update (weights R A w) (some i) 0 := by
  have hs : ∑ j ∈ insert i A, Function.update w i 0 j = ∑ j ∈ A, w j := by
    rw [Finset.sum_insert hi,Function.update_self,zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Function.update_of_ne hji _ _
  funext j
  cases j with
  | none => simp only [weights,hs,Function.update_of_ne (by simp : (none : Option κ) ≠ some i)]
  | some j =>
    by_cases hji : j=i
    · subst j; simp [weights]
    · simp [weights,hji]

omit [Fintype κ] in
theorem insert_bound {A : Finset κ} {w : κ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ i ∈ A, |w i| ≤ L) (i : κ) :
    ∀ j ∈ insert i A, |Function.update w i 0 j| ≤ L := by
  intro j hj
  by_cases he : j=i
  · subst j; simpa using hL
  · rw [Function.update_of_ne he]
    exact hw j ((Finset.mem_insert.mp hj).resolve_left he)

omit [Fintype κ] in
theorem maintained_insert (p : κ → E) (b : E) (R : ℝ) (A : Finset κ) (i : κ) :
    maintainedSet (vertices p b R) (support (insert i A)) =
      insert (vertices p b R (some i)) (maintainedSet (vertices p b R) (support A)) := by
  rw [support_insert]
  simp only [maintainedSet,Finset.coe_insert,Set.image_insert_eq]

/-- Every actual major cycle from an anchored NNLS state pulls back to
one actual NNLS update. Neither its output corral nor its length is assumed. -/
theorem major_pullback {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {A : Finset κ} {w : κ → ℝ} (hw : LeastSquaresProjectionOn p b A w)
    {C' : Set E} {y' : E} {n : ℕ}
    (run : WolfeMajorCycle oracle (maintainedSet (vertices p b R) (support A))
      (weightedPoint p A w-b) C' y' n) :
    ∃ B u path, NNLSMajorStep p b A w B u path ∧ path.length = n ∧
      C' = maintainedSet (vertices p b R) (support B) ∧ y' = weightedPoint p B u-b := by
  have hRp : 0 < R := by rw [hR]; positivity
  obtain ⟨j,hj⟩ := (horacle (weightedPoint p A w-b)).1
  have hmin := (horacle (weightedPoint p A w-b)).2
  rw [← hj] at hmin
  cases j with
  | none =>
    have hh := run.1
    rw [← hj] at hh
    exact (not_lt_of_ge (anchor_price hw).ge hh).elim
  | some i =>
    have hsel := (entering_iff hw hRp i).mp ⟨by rw [hj]; exact run.1,hmin⟩
    have hi : i ∉ A := by
      intro hi
      have hn := normal_on hw i hi
      change nnlsGradient p b A w i = 0 at hn
      rw [hn] at hsel
      exact (lt_irrefl 0 hsel.1)
    let v := Function.update w i 0
    have hX : maintainedSet (vertices p b R) (support (insert i A)) =
        insert (oracle (weightedPoint p A w-b)) (maintainedSet (vertices p b R) (support A)) := by
      rw [maintained_insert,hj]
    have hv : weightedPoint (vertices p b R) (support (insert i A)) (weights R (insert i A) v) =
        weightedPoint p A w-b := by
      rw [weightedPoint_eq p b hRp.ne',nnls_insert_warm_point p A w i hi]
    obtain ⟨B,U,path,hlen,hcorr,hC,hy⟩ := run.fixed_labels (vertices p b R)
      (affineIndependent hp b hRp.ne') (support (insert i A)) (weights R (insert i A) v)
      hX (weights_sum R _ v) hv
    obtain ⟨B',u,path',hB,hU,hpath,hcorr'⟩ := correction_pullback hL hR hproj hcorr
      (insert i A) v rfl (fun _ _ => rfl) (insert_bound hL (hproj A w hw) i)
    refine ⟨B',u,path',⟨i,hi,hsel.1,hsel.2,hcorr'⟩,?_,?_,?_⟩
    · simpa only [hpath,List.length_map] using hlen
    · rw [hB] at hC
      exact hC.symm
    · rw [hB,hU,weightedPoint_eq p b hRp.ne'] at hy
      exact hy.symm

/-- Forward transfer of one actual insertion and correction. Only the
oracle's agreement with this entering choice is needed; for the simplex
family it follows from the proved strict gradient minimum. -/
theorem major_forward {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (hw : LeastSquaresProjectionOn p b A w) (hwpos : ∀ j ∈ A, 0 < w j)
    (i : κ) (hi : i ∉ A) (hneg : nnlsGradient p b A w i < 0)
    (hmin : ∀ j, nnlsGradient p b A w i ≤ nnlsGradient p b A w j)
    (hcorr : CorrectionPath (LeastSquaresProjectionOn p b) (insert i A) (Function.update w i 0) B u path)
    (hchoice : oracle (weightedPoint p A w-b) = vertices p b R (some i)) :
    WolfeMajorCycle oracle (maintainedSet (vertices p b R) (support A)) (weightedPoint p A w-b)
      (maintainedSet (vertices p b R) (support B)) (weightedPoint p B u-b) path.length := by
  have hRp : 0 < R := by rw [hR]; positivity
  have hq := affineIndependent hp b hRp.ne'
  have hwb := insert_bound hL (hproj A w hw) i
  have hmass : 0 < weights R (insert i A) (Function.update w i 0) none :=
    (by norm_num : (0 : ℝ) < 1/2).trans (anchor_half hL _ hR _ (Finset.card_le_univ _) _ hwb)
  have hnonneg : ∀ j ∈ support (insert i A), 0 ≤ weights R (insert i A) (Function.update w i 0) j := by
    intro j hj
    cases j with
    | none => exact hmass.le
    | some j =>
      have hj' := (some_mem (insert i A) j).mp hj
      change 0 ≤ Function.update w i 0 j / R
      by_cases he : j=i
      · subst j; simp
      · rw [Function.update_of_ne he]
        exact div_nonneg (hwpos j ((Finset.mem_insert.mp hj').resolve_left he)).le hRp.le
  have hc := correction_forward hL hR hproj hcorr hwb
  have hmajor := WolfeMajorCycle.of_fixed_labels (oracle := oracle)
    (C := maintainedSet (vertices p b R) (support A)) (y := weightedPoint p A w-b)
    (C' := maintainedSet (vertices p b R) (support B)) (y' := weightedPoint p B u-b)
    (vertices p b R) hq
    (support (insert i A)) (support B) (weights R (insert i A) (Function.update w i 0))
    (weights R B u) (path.map support) (by rw [hchoice]; exact ((entering_iff hw hRp i).mpr ⟨hneg,hmin⟩).1)
    (by rw [maintained_insert,hchoice]) hnonneg (weights_sum R _ _)
    (by rw [weightedPoint_eq p b hRp.ne',nnls_insert_warm_point p A w i hi])
    (by
      intro j _ hj
      rw [hchoice] at hj
      have he := hq.injective hj
      subst j
      simp [weights])
    (by
      intro j hj hji
      cases j with
      | none => exact hmass
      | some j =>
        have he : j ≠ i := by intro he; subst j; exact hji hchoice.symm
        change 0 < Function.update w i 0 j / R
        rw [Function.update_of_ne he]
        exact div_pos (hwpos j ((Finset.mem_insert.mp ((some_mem _ _).mp hj)).resolve_left he)) hRp)
    hc rfl (weightedPoint_eq p b hRp.ne' B u)
  simpa only [List.length_map] using hmajor

end Anchor
end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ResetProjection

namespace SPLP.Simplex.Reset
noncomputable section
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If a zero warm coefficient has a negative projected value, every maximal
feasible segment has length zero. -/
theorem zero_warm_forces_zero_step {A : Finset ι} {w z : ι → ℝ} {θ : ℝ}
    (hs : MaximalFeasibleStep A w z θ) {i : ι} (hi : i∈A)
    (hw : w i=0) (hz : z i<0) : θ=0 := by
  have hnonneg := hs.2.2.1 i hi
  simp only [mixWeights,hw,mul_zero,zero_add] at hnonneg
  nlinarith [hs.1]

/-- The zero-step portion of the reset is independent of all deletion
choices. Every completed correction deletes all old vertices and keeps the
protected new support. The hypotheses concern actual affine projections on
all intermediate subsets; no correction path or deletion order is assumed. -/
theorem purge_zero_old_support (v : ι → V) (A₀ P : Finset ι)
    (hprojection : ∀ A⊆A₀, P⊆A → ∀ z, AffineProjectionOn v A z →
      (∀ i∈P,0<z i) ∧ (∀ i∈A,i∉P → z i<0))
    {A B : Finset ι} {w u : ι → ℝ} {n : ℕ}
    (run : MinorCorrection v A w B u n)
    (hA : A⊆A₀) (hPA : P⊆A) (hwp : ∀ i∈P,0<w i)
    (hwzero : ∀ i∈A,i∉P → w i=0) : B=P := by
  revert hA hPA hwp hwzero
  induction run with
  | @accept A w z hz hpos =>
    intro hA hPA hwp hwzero
    apply Finset.Subset.antisymm _ hPA
    intro i hi
    by_contra hip
    have hn := (hprojection A hA hPA z hz).2 i hi hip
    exact (not_lt_of_ge (hpos i hi).le) hn
  | @delete A w z θ D B u n hz hbad hs hdel next ih =>
    intro hA hPA hwp hwzero
    have hp := hprojection A hA hPA z hz
    obtain ⟨i,hi,hzi⟩ := hbad
    have hip : i∉P := by
      intro hip
      exact (not_lt_of_ge hzi) (hp.1 i hip)
    have hθ : θ=0 := zero_warm_forces_zero_step hs hi (hwzero i hi hip) (hp.2 i hi hip)
    have hm : mixWeights w z θ=w := by
      funext i
      simp [mixWeights,hθ]
    have hPD : Disjoint P D := by
      rw [Finset.disjoint_left]
      intro j hj hjD
      have hjzero := (Finset.mem_filter.mp (hdel.2.1 hjD)).2
      rw [hm] at hjzero
      exact (ne_of_gt (hwp j hj)) hjzero
    apply ih
    · exact Finset.Subset.trans Finset.sdiff_subset hA
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨hPA hj,fun hjD => Finset.disjoint_left.mp hPD hj hjD⟩
    · simpa only [hm] using hwp
    · intro j hj hjP
      rw [hm]
      exact hwzero j (Finset.mem_sdiff.mp hj).1 hjP

def boundaryFraction (t β : ℝ) : ℝ := (1-t)/(1-t-β)

theorem boundaryFraction_bounds {t β : ℝ} (ht : t<1) (hβ : β<0) :
    0<boundaryFraction t β ∧ boundaryFraction t β<1 := by
  have hd : 0<1-t-β := by linarith
  constructor
  · exact div_pos (sub_pos.mpr ht) hd
  · unfold boundaryFraction
    rw [div_lt_one hd]
    linarith

theorem boundaryFraction_cancels {t β : ℝ} (ht : t<1) (hβ : β<0) :
    (1-boundaryFraction t β)*(1-t)+boundaryFraction t β*β=0 := by
  have hd : 1-t-β≠0 := ne_of_gt (by linarith)
  unfold boundaryFraction
  field_simp
  ring

omit [DecidableEq ι] in
/-- All old coefficients vanish simultaneously at the first boundary, while
both new coefficients are strictly positive there. -/
theorem first_boundary_coefficients (u : ι → ℝ) {t β γ : ℝ}
    (ht : 0<t ∧ t<1) (hβ : β<0) (hγ : 0<γ) (hs : 0<1-β-γ) :
    (∀ i,mixWeights (resetWeights u (1-t) t) (resetWeights u β γ)
      (boundaryFraction t β) (some (some i))=0) ∧
    0<mixWeights (resetWeights u (1-t) t) (resetWeights u β γ)
      (boundaryFraction t β) (some none) ∧
    0<mixWeights (resetWeights u (1-t) t) (resetWeights u β γ)
      (boundaryFraction t β) none := by
  have hf := boundaryFraction_bounds ht.2 hβ
  have he := boundaryFraction_cancels ht.2 hβ
  refine ⟨?_,?_,?_⟩
  · intro i
    dsimp only [mixWeights,resetWeights]
    linear_combination u i*he
  · change 0<(1-boundaryFraction t β)*t+boundaryFraction t β*γ
    exact add_pos (mul_pos (sub_pos.mpr hf.2) ht.1) (mul_pos hf.1 hγ)
  · dsimp only [mixWeights,resetWeights]
    have hz : 1-(1-t)-t=0 := by ring
    rw [hz,mul_zero,zero_add]
    exact mul_pos hf.1 hs

omit [DecidableEq ι] in
/-- The first ratio boundary is forced for every legal maximal-step choice.
This proves simultaneity of the first tied old deletions without fixing an
ordering or a floating-point tie convention. -/
theorem first_boundary_forced [Fintype ι] [Nonempty ι] (u : ι → ℝ)
    (hu : ∀ i,0<u i) {t β γ θ : ℝ}
    (ht : 0<t ∧ t<1) (hβ : β<0) (hγ : 0<γ) (hs : 0<1-β-γ)
    (hstep : MaximalFeasibleStep Finset.univ (resetWeights u (1-t) t)
      (resetWeights u β γ) θ) : θ=boundaryFraction t β := by
  have hf := boundaryFraction_bounds ht.2 hβ
  have hc := first_boundary_coefficients u ht hβ hγ hs
  have hlow : boundaryFraction t β≤θ := by
    apply hstep.2.2.2 _ hf.1.le hf.2.le
    rintro (_ | (_ | i)) _
    · exact hc.2.2.le
    · exact hc.2.1.le
    · exact (hc.1 i).ge
  have hupp : θ≤boundaryFraction t β := by
    let i : ι := Classical.choice inferInstance
    have hn := hstep.2.2.1 (some (some i)) (Finset.mem_univ _)
    dsimp only [mixWeights,resetWeights] at hn
    have hprod : 0≤((1-θ)*(1-t)+θ*β)*u i := by nlinarith only [hn]
    have hcoef : 0≤(1-θ)*(1-t)+θ*β := nonneg_of_mul_nonneg_left hprod (hu i)
    have hd : 0<1-t-β := by linarith [ht.2]
    unfold boundaryFraction
    rw [le_div_iff₀ hd]
    nlinarith only [hcoef]
  exact le_antisymm hupp hlow

/-- The exact complete deletion conclusion, combining the simultaneous first
boundary with every possible subsequent sequence of zero-length deletions.
Projection hypotheses can be supplied by `reset_projection_unique` on the
full old support and `reset_actual_projection_signs` on its subsets. -/
theorem delete_entire_old_support [Fintype ι] [Nonempty ι]
    (v : ι → V) (p s : V) (u : ι → ℝ) (hu : ∀ i,0<u i)
    {t β γ : ℝ} (ht : 0<t ∧ t<1) (hβ : β<0) (hγ : 0<γ) (hs : 0<1-β-γ)
    (hfirst : ∀ z,AffineProjectionOn (resetVertices v p s) Finset.univ z →
      z=resetWeights u β γ)
    (hprojection : ∀ A : Finset (Option (Option ι)), {none,some none}⊆A →
      ∀ z,AffineProjectionOn (resetVertices v p s) A z →
        (∀ i∈({none,some none} : Finset (Option (Option ι))),0<z i) ∧
        (∀ i∈A,i∉({none,some none} : Finset (Option (Option ι))) → z i<0))
    {B : Finset (Option (Option ι))} {z : Option (Option ι) → ℝ} {n : ℕ}
    (run : MinorCorrection (resetVertices v p s) Finset.univ
      (resetWeights u (1-t) t) B z n) : B={none,some none} := by
  cases run with
  | accept hp hz =>
    let i : ι := Classical.choice inferInstance
    have hn := hz (some (some i)) (Finset.mem_univ _)
    rw [hfirst _ hp] at hn
    exact ((not_lt_of_ge (mul_neg_of_neg_of_pos hβ (hu i)).le) hn).elim
  | @delete A w z θ D B z' n hp hbad hstep hdel next =>
    have hz := hfirst z hp
    have hθ : θ=boundaryFraction t β := by
      rw [hz] at hstep
      exact first_boundary_forced u hu ht hβ hγ hs hstep
    have hc := first_boundary_coefficients u ht hβ hγ hs
    have hpositive : ∀ i∈({none,some none} : Finset (Option (Option ι))),
        0<mixWeights (resetWeights u (1-t) t) z θ i := by
      intro i hi
      rw [hz,hθ]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hc.2.2
      · exact hc.2.1
    have hprotected : ({none,some none} : Finset (Option (Option ι)))⊆Finset.univ\D := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hiD
      have hzero := (Finset.mem_filter.mp (hdel.2.1 hiD)).2
      exact (ne_of_gt (hpositive i hi)) hzero
    apply purge_zero_old_support (resetVertices v p s) Finset.univ {none,some none}
      (fun A _ hA => hprojection A hA) next (Finset.subset_univ _) hprotected hpositive
    intro i _ hiP
    rw [hz,hθ]
    rcases i with _ | (_ | i)
    · simp at hiP
    · simp at hiP
    · exact hc.1 i

end
end SPLP.Simplex.Reset

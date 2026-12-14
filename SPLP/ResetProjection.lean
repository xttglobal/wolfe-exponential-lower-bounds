/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ResetScalars
import SPLP.PairedCorral

namespace SPLP.Simplex.Reset
noncomputable section
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- Stationarity on a finite affine family certifies the actual projection,
without a positivity assumption on the affine coefficients. -/
theorem affine_projection_of_stationarity (v : ι → V) (w : ι → ℝ)
    (hs : ∑ i,w i=1) (t : ℝ)
    (hi : ∀ i,inner ℝ (v i) (∑ j,w j • v j)=t) :
    AffineProjectionOn v Finset.univ w ∧
    (∀ x∈affineSpan ℝ (Set.range v), ‖x‖≤‖∑ j,w j • v j‖ → x=∑ j,w j • v j) := by
  classical
  let y := ∑ j,w j • v j
  have hy : y∈affineSpan ℝ (Set.range v) := by
    simpa only [weightedPoint,maintainedSet,Finset.coe_univ,Set.image_univ] using
      (weightedPoint_mem_affineSpan (p := v) (A := Finset.univ) hs)
  have ht : ‖y‖^2=t := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs;dsimp [y]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    change (∑ i,w i*inner ℝ (v i) (∑ j,w j • v j))=t
    simp only [hi,← Finset.sum_mul,hs,one_mul]
  have hall : ∀ x∈affineSpan ℝ (Set.range v),inner ℝ x y=‖y‖^2 := by
    intro x hx
    apply affineSpan_induction (p := fun x => inner ℝ x y=‖y‖^2) hx
    · rintro _ ⟨i,rfl⟩
      exact (hi i).trans ht.symm
    · intro c x y z hx hy hz
      simp only [vsub_eq_sub,vadd_eq_add,inner_add_left,inner_smul_left,inner_sub_left,
        hx,hy,hz,sub_self,mul_zero,zero_add]
  constructor
  · refine ⟨hs,?_⟩
    intro x hx
    have hx' : x∈affineSpan ℝ (Set.range v) := by
      simpa only [maintainedSet,Finset.coe_univ,Set.image_univ] using hx
    have hn := norm_sq_add_distance_le (hall x hx').ge
    change ‖y‖≤‖x‖
    nlinarith [sq_nonneg ‖x-y‖,norm_nonneg x,norm_nonneg y]
  · intro x hx hn
    have hd := norm_sq_add_distance_le (hall x hx).ge
    have hz : ‖x-y‖=0 := by nlinarith [norm_nonneg (x-y),norm_nonneg x,norm_nonneg y]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Old vertices, followed by the two new vertices p and s. The nested option
index is used only to expose all three coefficient classes explicitly. -/
def resetVertices (v : ι → V) (p s : V) : Option (Option ι) → V
  | none => s
  | some none => p
  | some (some i) => v i

def resetWeights (u : ι → ℝ) (β γ : ℝ) : Option (Option ι) → ℝ
  | none => 1-β-γ
  | some none => γ
  | some (some i) => β*u i

theorem resetWeights_sum (u : ι → ℝ) (hu : ∑ i,u i=1) (β γ : ℝ) :
    ∑ i,resetWeights u β γ i=1 := by
  simp only [Fintype.sum_option,resetWeights,← Finset.mul_sum,hu,mul_one]
  ring

theorem resetWeights_point (v : ι → V) (u : ι → ℝ) (p s : V) (β γ : ℝ) :
    ∑ i,resetWeights u β γ i • resetVertices v p s i =
      β • (∑ i,u i • v i)+γ • p+(1-β-γ) • s := by
  simp only [Fintype.sum_option,resetWeights,resetVertices,mul_smul,← Finset.smul_sum]
  module

/-- The actual affine projection on every old subset together with p and s.
The Gram hypotheses are exactly those of the printed reference coordinates;
q is unrestricted above a and comes from the subset's affine minimum. -/
theorem reset_affine_projection (v : ι → V) (u : ι → ℝ) (p s : V)
    {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q)
    (hu : ∑ i,u i=1)
    (hvz : ∀ i,inner ℝ (v i) (∑ j,u j • v j)=q)
    (hvp : ∀ i,inner ℝ (v i) p=a/2) (hvs : ∀ i,inner ℝ (v i) s=0)
    (hpp : inner ℝ p p=a/4+2*h^2+M^2)
    (hss : inner ℝ s s=h^2+16*M^2) (hps : inner ℝ p s=h^2-4*M^2) :
    AffineProjectionOn (resetVertices v p s) Finset.univ
      (resetWeights u (beta a h M q) (gamma a h M q)) ∧
    (∀ x∈affineSpan ℝ (Set.range (resetVertices v p s)),
      ‖x‖≤‖∑ i,resetWeights u (beta a h M q) (gamma a h M q) i • resetVertices v p s i‖ →
      x=∑ i,resetWeights u (beta a h M q) (gamma a h M q) i • resetVertices v p s i) := by
  apply affine_projection_of_stationarity _ _ (resetWeights_sum u hu _ _)
    (q*beta a h M q+a*gamma a h M q/2)
  intro i
  rw [resetWeights_point]
  have hsz : inner ℝ s (∑ j,u j • v j)=0 := by
    rw [inner_sum]
    simp only [inner_smul_right,real_inner_comm (v _) s,hvs,mul_zero,Finset.sum_const_zero]
  have hpz : inner ℝ p (∑ j,u j • v j)=a/2 := by
    rw [inner_sum]
    simp only [inner_smul_right,real_inner_comm (v _) p,hvp,← Finset.sum_mul,hu,one_mul]
  have hsp : inner ℝ s p=h^2-4*M^2 := by rw [real_inner_comm];exact hps
  rcases i with _ | (_ | i)
  · simp only [resetVertices,inner_add_right,inner_smul_right,hsz,hsp,hss,mul_zero,zero_add]
    have he := beta_equation (M := M) ha hh hq
    dsimp only [cross] at he
    linear_combination -he
  · simp only [resetVertices,inner_add_right,inner_smul_right,hpz,hpp,hps]
    have he₁ := gamma_equation (q := q) (h := h) (M := M) ha
    have he₂ := beta_equation (M := M) ha hh hq
    dsimp only [E,L,cross] at he₁ he₂
    linear_combination he₁-he₂
  · simp only [resetVertices,inner_add_right,inner_smul_right,hvz,hvp,hvs,mul_zero,add_zero]
    ring

/-- Every actual projection choice has the explicit coefficients. This is
what permits quantification over all legal correction executions. -/
theorem reset_projection_unique (v : ι → V) (u : ι → ℝ) (p s : V)
    (hind : AffineIndependent ℝ (resetVertices v p s))
    {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q)
    (hu : ∑ i,u i=1)
    (hvz : ∀ i,inner ℝ (v i) (∑ j,u j • v j)=q)
    (hvp : ∀ i,inner ℝ (v i) p=a/2) (hvs : ∀ i,inner ℝ (v i) s=0)
    (hpp : inner ℝ p p=a/4+2*h^2+M^2)
    (hss : inner ℝ s s=h^2+16*M^2) (hps : inner ℝ p s=h^2-4*M^2)
    {w : Option (Option ι) → ℝ} (hw : AffineProjectionOn (resetVertices v p s) Finset.univ w) :
    w=resetWeights u (beta a h M q) (gamma a h M q) := by
  classical
  have h := reset_affine_projection v u p s ha hh hq hu hvz hvp hvs hpp hss hps
  funext i
  apply projection_weights_eq hind hw (resetWeights_sum u hu _ _) _ i (Finset.mem_univ i)
  simpa only [maintainedSet,Finset.coe_univ,Set.image_univ,weightedPoint] using h.2

/-- Sign information for every actual affine projection, with all old
coefficients strictly negative and both new coefficients strictly positive. -/
theorem reset_actual_projection_signs (v : ι → V) (u : ι → ℝ) (p s : V)
    (hind : AffineIndependent ℝ (resetVertices v p s))
    {a h M q : ℝ} (ha : 0<a) (ha1 : a≤1) (hh0 : 0<h)
    (hh : h^2<a/16) (hM : 8≤M) (hq : a≤q)
    (hu : ∑ i,u i=1) (hupos : ∀ i,0<u i)
    (hvz : ∀ i,inner ℝ (v i) (∑ j,u j • v j)=q)
    (hvp : ∀ i,inner ℝ (v i) p=a/2) (hvs : ∀ i,inner ℝ (v i) s=0)
    (hpp : inner ℝ p p=a/4+2*h^2+M^2)
    (hss : inner ℝ s s=h^2+16*M^2) (hps : inner ℝ p s=h^2-4*M^2)
    {w : Option (Option ι) → ℝ} (hw : AffineProjectionOn (resetVertices v p s) Finset.univ w) :
    (∀ i,w (some (some i))<0) ∧ 0<w (some none) ∧ 0<w none := by
  rw [reset_projection_unique v u p s hind ha hh0 hq hu hvz hvp hvs hpp hss hps hw]
  obtain ⟨_,hb,hγ,hs⟩ := reset_projection_signs ha ha1 hh0 hh hM hq
  exact ⟨fun i => mul_neg_of_neg_of_pos hb (hupos i),hγ,hs⟩

def firstVertices (v : ι → V) (p : V) : Option ι → V
  | none => p
  | some i => v i

def firstWeights (u : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => (1-t)*u i

theorem firstWeights_sum (u : ι → ℝ) (hu : ∑ i,u i=1) (t : ℝ) :
    ∑ i,firstWeights u t i=1 := by
  simp only [Fintype.sum_option,firstWeights,← Finset.mul_sum,hu,mul_one]
  ring

omit [Fintype ι] in
theorem firstWeights_positive (u : ι → ℝ) (hu : ∀ i,0<u i) {t : ℝ}
    (ht : 0<t ∧ t<1) : ∀ i,0<firstWeights u t i := by
  rintro (_ | i)
  · exact ht.1
  · exact mul_pos (sub_pos.mpr ht.2) (hu i)

theorem firstWeights_point (v : ι → V) (u : ι → ℝ) (p : V) (t : ℝ) :
    ∑ i,firstWeights u t i • firstVertices v p i=(1-t) • (∑ i,u i • v i)+t • p := by
  simp only [Fintype.sum_option,firstWeights,firstVertices,mul_smul,← Finset.smul_sum]
  module

/-- The first reset transition is an actual corral, with the printed affine
coefficient t. Positivity and optimality are proved, rather than assumed. -/
theorem first_transition_corral (v : ι → V) (u : ι → ℝ) (p : V)
    (hind : AffineIndependent ℝ (firstVertices v p))
    {a h M : ℝ} (ha : 0<a) (ha1 : a≤1) (hM : 8≤M)
    (hu : ∑ i,u i=1) (hupos : ∀ i,0<u i)
    (hvz : ∀ i,inner ℝ (v i) (∑ j,u j • v j)=a)
    (hvp : ∀ i,inner ℝ (v i) p=a/2)
    (hpp : inner ℝ p p=a/4+2*h^2+M^2) :
    IsCorralAt (Set.range (firstVertices v p))
      (∑ i,firstWeights u (firstT a h M) i • firstVertices v p i) := by
  apply corral_of_positive_stationarity _ hind _
    (firstWeights_positive u hupos (firstT_bounds ha ha1 hM))
    (firstWeights_sum u hu _) (a-a*firstT a h M/2)
  intro i
  rw [firstWeights_point]
  have hpz : inner ℝ p (∑ j,u j • v j)=a/2 := by
    rw [inner_sum]
    simp only [inner_smul_right,real_inner_comm (v _) p,hvp,← Finset.sum_mul,hu,one_mul]
  rcases i with _ | i
  · simp only [firstVertices,inner_add_right,inner_smul_right,hpz,hpp]
    linear_combination firstT_equation (h := h) (M := M) ha
  · simp only [firstVertices,inner_add_right,inner_smul_right,hvz,hvp]
    ring

/-- Every legal minor-correction execution after the first insertion accepts
its first projection and keeps all old vertices together with p. -/
theorem first_transition_correction [DecidableEq ι] (v : ι → V) (u : ι → ℝ) (p : V)
    (hind : AffineIndependent ℝ (firstVertices v p))
    {a h M : ℝ} (ha : 0<a) (ha1 : a≤1) (hM : 8≤M)
    (hu : ∑ i,u i=1) (hupos : ∀ i,0<u i)
    (hvz : ∀ i,inner ℝ (v i) (∑ j,u j • v j)=a)
    (hvp : ∀ i,inner ℝ (v i) p=a/2)
    (hpp : inner ℝ p p=a/4+2*h^2+M^2)
    {A : Finset (Option ι)} {w z : Option ι → ℝ} {n : ℕ}
    (run : MinorCorrection (firstVertices v p) Finset.univ w A z n) :
    A=Finset.univ ∧ n=1 ∧ z=firstWeights u (firstT a h M) := by
  classical
  have hc := first_transition_corral v u p hind ha ha1 hM hu hupos hvz hvp hpp
  obtain ⟨κ,hκ,p',w',hr,_,_,_,_,_,_,huniq⟩ := hc
  have hu' : ∀ x∈affineSpan ℝ (maintainedSet (firstVertices v p) Finset.univ),
      ‖x‖≤‖weightedPoint (firstVertices v p) Finset.univ (firstWeights u (firstT a h M))‖ →
      x=weightedPoint (firstVertices v p) Finset.univ (firstWeights u (firstT a h M)) := by
    simpa only [maintainedSet,Finset.coe_univ,Set.image_univ,weightedPoint] using huniq
  have h := minorCorrection_forced_accept hind (firstWeights_sum u hu _)
    (fun i _ => firstWeights_positive u hupos (firstT_bounds ha ha1 hM) i) hu' run
  exact ⟨h.1,h.2.1,funext (fun i => h.2.2 i (Finset.mem_univ i))⟩

end
end SPLP.Simplex.Reset

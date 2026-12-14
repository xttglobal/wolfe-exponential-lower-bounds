/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRunExistence

namespace SPLP.Simplex
noncomputable section

def PriceDecision (k : ℕ) (z : Space k) : Prop :=
  (∀ i,0 ≤ nnlsPrice k z i) ∨ ∃ i,nnlsPrice k z i<0 ∧ ∀ j,j≠i → nnlsPrice k z i<nnlsPrice k z j

def SupportPriceCertificate (k : ℕ) (A : Finset (Coord k)) : Prop :=
  ∃ a : Coord k → ℝ,AffineProjectionOn (vertices k) A a ∧ (∀ i∈A,0<a i) ∧
    PriceDecision k (weightedPoint (vertices k) A a)

theorem support_certificate_of_corral (k : ℕ) (A : Finset (Coord k)) (z : Space k)
    (hc : IsCorralAt (maintainedSet (vertices k) A) z) (hd : PriceDecision k z) :
    SupportPriceCertificate k A := by
  obtain ⟨a,hp,_,he,ha,_⟩ := hc.reindex (vertices_linearIndependent k).affineIndependent.injective
  exact ⟨a,ha,hp,by rwa [he]⟩

theorem embedded_reference_state {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (e : ι → Coord k) (he : Function.Injective e) (p : ι → Space k)
    (hp : p=vertices k ∘ e) (A : Finset ι) (a : ι → ℝ)
    (ha : AffineProjectionOn p A a) (hpos : ∀ i∈A,0<a i) :
    AffineProjectionOn (vertices k) (A.image e) (Embedding.weights e a) ∧
    (∀ i∈A.image e,0<Embedding.weights e a i) ∧
    weightedPoint (vertices k) (A.image e) (Embedding.weights e a)=weightedPoint p A a := by
  refine ⟨?_,?_,?_⟩
  · rw [Embedding.affineProjection_image_iff _ _ he,Embedding.weights_comp _ he,← hp]
    exact ha
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [Embedding.weights_apply _ he]
    exact hpos j hj
  · rw [Embedding.weightedPoint_image _ _ he,Embedding.weights_comp _ he,← hp]

theorem prefix_support_certificate (k : ℕ) (A : Finset (Coord k))
    (h : SupportPriceCertificate k A) : SupportPriceCertificate (k+1) (prefixFullSupport k A) := by
  obtain ⟨a,ha,hpos,hd⟩ := h
  have he : pad k ∘ vertices k=vertices (k+1) ∘ padIndex k := by funext i;exact pad_vertices k i
  obtain ⟨hproj,hpositive,hpoint⟩ := embedded_reference_state (k+1) (padIndex k)
    (padIndex_injective k) (pad k ∘ vertices k) he A a (padded_projection k A a ha) hpos
  rw [padded_weightedPoint] at hpoint
  refine ⟨Embedding.weights (padIndex k) a,hproj,hpositive,?_⟩
  change PriceDecision (k+1) (weightedPoint (vertices (k+1)) (A.image (padIndex k)) (Embedding.weights (padIndex k) a))
  rw [hpoint]
  rcases hd with hstop | ⟨i,hneg,hunique⟩
  · have ht := terminal_reference_state k A a ha.1 hpos hstop
    rw [ht.1]
    exact Or.inr ⟨newPIndex k,initial_unique_nnls_entering k⟩
  · right
    refine ⟨padIndex k i,by rwa [padded_old_price],?_⟩
    intro j hj
    rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
    · rw [padded_old_price,padded_old_price]
      exact hunique l (fun h => hj (congrArg (padIndex k) h))
    · exact padded_negative_below_new k A a ha i hneg 0
    · exact padded_negative_below_new k A a ha i hneg 1
    · exact padded_negative_below_new k A a ha i hneg 2

theorem replay_support_certificate (k : ℕ) (A : Finset (Coord k))
    (h : SupportPriceCertificate k A) : SupportPriceCertificate (k+1) (replayFullSupport k A) := by
  obtain ⟨a,ha,hpos,hd⟩ := h
  let b := PairExtension.weights (replayScale k (weightedPoint (vertices k) A a)) a
  have hb := (PairExtension.positive_iff A a (replayScale_bounds k (affine_weights_norm_pos k A a ha.1))).mpr hpos
  obtain ⟨hproj,hpositive,hpoint⟩ := embedded_reference_state (k+1) (replayFamilyIndex k)
    (replayFamilyIndex_injective k) (replayFamily k) (replayFamily_eq k) (PairExtension.support A) b
    (replay_projection k A a ha) hb
  have he : weightedPoint (replayFamily k) (PairExtension.support A) b=
      replayPoint k (weightedPoint (vertices k) A a) := replay_weights_point k A a _
  rw [he] at hpoint
  refine ⟨Embedding.weights (replayFamilyIndex k) b,hproj,hpositive,?_⟩
  change PriceDecision (k+1) (weightedPoint (vertices (k+1))
    ((PairExtension.support A).image (replayFamilyIndex k)) (Embedding.weights (replayFamilyIndex k) b))
  rw [hpoint]
  rcases hd with hstop | ⟨i,hneg,hunique⟩
  · left
    intro j
    rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
    · rw [replay_nnlsPrice_old]
      exact mul_nonneg (replayPriceFactor_pos k (affine_weights_norm_pos k A a ha.1)).le (hstop l)
    · exact nnlsPrice_nonneg _ _ _ (replay_p_excess_pos k A a ha.1 (fun i hi => (hpos i hi).le)).le
    · exact nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ false).ge
    · exact nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ true).ge
  · exact Or.inr ⟨padIndex k i,replay_unique_entering k A a ha.1 (fun i hi => (hpos i hi).le) i hneg hunique⟩

/-- Every support on the proved recursive list has an actual positive
projection whose full-input prices either stop or have a unique negative
minimum. This does not assume uniqueness as part of the run semantics. -/
theorem nnlsSupportList_price_certificate (k : ℕ) (A : Finset (Coord k))
    (hA : A∈nnlsSupportList k) : SupportPriceCertificate k A := by
  induction k with
  | zero =>
    have hA' : A={none} := by simpa only [nnlsSupportList,List.mem_singleton] using hA
    subst A
    refine ⟨replayInitialWeights 0,replayInitialWeights_projection 0,?_,Or.inl ?_⟩
    · intro i hi
      have he : i=none := Finset.mem_singleton.mp hi
      subst i
      simp [replayInitialWeights]
    · intro i
      rw [coord_zero_eq_none i,replayInitialWeights_point,nnlsPrice_eq,vertices_none,
        real_inner_self_eq_norm_sq,sub_self,mul_zero]
  | succ k ih =>
    simp only [nnlsSupportList,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with (⟨B,hB,rfl⟩ | (rfl | rfl | rfl)) | ⟨B,hB,rfl⟩
    · exact prefix_support_certificate k B (ih B hB)
    · refine ⟨firstFullRefWeights k,first_full_projection k,first_full_weights_positive k,?_⟩
      rw [first_full_point]
      exact Or.inr ⟨newSIndex k,firstPoint_unique_nnls_entering k⟩
    · refine ⟨psFullRefWeights k,ps_full_projection k,?_,?_⟩
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        rw [psFullRefWeights,Embedding.weights_apply _ (resetFamilyIndex_injective k)]
        exact resetPairWeights_pos k j hj
      · rw [ps_full_point]
        exact Or.inr ⟨newRIndex k,psPoint_unique_nnls_entering k⟩
    · exact support_certificate_of_corral (k+1) _ _ (replay_empty_support_corral k)
        (Or.inr ⟨none,replay_initial_unique_entering k⟩)
    · exact replay_support_certificate k B (ih B hB)

end
end SPLP.Simplex

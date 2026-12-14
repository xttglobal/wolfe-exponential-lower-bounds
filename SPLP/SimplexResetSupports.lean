/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetProjection

namespace SPLP.Simplex
noncomputable section

def resetPair (k : ℕ) : Finset (Option (Option (TerminalIndex k))) := {none,some none}

/-- Every projection onto the literal final p/s pair has the printed
coefficient theta, hence both coefficients are strictly positive. -/
theorem reset_pair_projection (k : ℕ) {w : Option (Option (TerminalIndex k)) → ℝ}
    (hw : AffineProjectionOn (resetFamily k) (resetPair k) w) :
    w (some none)=Reset.theta (a k) (height (k+1)) (oscillation (k+1)) ∧
      w none=1-Reset.theta (a k) (height (k+1)) (oscillation (k+1)) := by
  have hsum : w none+w (some none)=1 := by simpa [resetPair] using hw.1
  have hpoint : weightedPoint (resetFamily k) (resetPair k) w=
      w none • s (Fin.last k)+w (some none) • p (Fin.last k) := by
    simp [weightedPoint,resetPair,resetFamily,Reset.resetVertices]
  have hn := affine_minimum_inner (affineSpan ℝ (maintainedSet (resetFamily k) (resetPair k)))
    (weightedPoint_mem_affineSpan hw.1) hw.2
  have hp : p (Fin.last k)∈affineSpan ℝ (maintainedSet (resetFamily k) (resetPair k)) := by
    apply subset_affineSpan
    exact ⟨some none,by simp [resetPair],rfl⟩
  have hs : s (Fin.last k)∈affineSpan ℝ (maintainedSet (resetFamily k) (resetPair k)) := by
    apply subset_affineSpan
    exact ⟨none,by simp [resetPair],rfl⟩
  have hpn := hn _ hp
  have hsn := hn _ hs
  have hsp : inner ℝ (s (Fin.last k)) (p (Fin.last k))=
      (height (k+1))^2-4*(oscillation (k+1))^2 := by
    rw [real_inner_comm]
    exact new_p_inner_s k
  rw [hpoint] at hpn hsn
  simp only [inner_add_right,inner_smul_right,new_p_inner_s,new_s_inner_self,
    new_p_inner_self,hsp] at hpn hsn
  have htheta : w (some none)=Reset.theta (a k) (height (k+1)) (oscillation (k+1)) := by
    unfold Reset.theta
    apply (eq_div_iff (Reset.E_pos (h := height (k+1)) (M := oscillation (k+1)) (a_pos k)).ne').mpr
    dsimp only [Reset.E,Reset.L]
    linear_combination hpn-hsn+20*(oscillation (k+1))^2*hsum
  exact ⟨htheta,by linarith⟩

theorem reset_pair_projection_positive (k : ℕ) {w : Option (Option (TerminalIndex k)) → ℝ}
    (hw : AffineProjectionOn (resetFamily k) (resetPair k) w) :
    ∀ i∈resetPair k,0<w i := by
  have he := reset_pair_projection k hw
  have ht := Reset.theta_bounds (h := height (k+1)) (a_pos k) (parameter_slack k).2.2.2.2
  intro i hi
  simp only [resetPair,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rw [he.2]
    exact sub_pos.mpr ht.2
  · rw [he.1]
    exact ht.1

/-- All surviving old indices of an arbitrary maintained reset support. -/
def resetOldIndices (k : ℕ) (A : Finset (Option (Option (TerminalIndex k)))) :
    Finset (TerminalIndex k) := Finset.univ.filter (fun i => some (some i)∈A)

theorem subsetResetIndex_range (k : ℕ) (A : Finset (Option (Option (TerminalIndex k))))
    (hA : resetPair k⊆A) :
    Set.range (subsetResetIndex (resetOldIndices k A))=(↑A : Set _) := by
  ext i
  constructor
  · rintro ⟨(_ | (_ | j)),rfl⟩
    · exact hA (by simp [resetPair,subsetResetIndex])
    · exact hA (by simp [resetPair,subsetResetIndex])
    · exact (Finset.mem_filter.mp j.property).2
  · intro hi
    rcases i with _ | (_ | j)
    · exact ⟨none,rfl⟩
    · exact ⟨some none,rfl⟩
    · exact ⟨some (some ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩),rfl⟩

theorem resetOldIndices_empty (k : ℕ) (A : Finset (Option (Option (TerminalIndex k))))
    (hA : resetPair k⊆A) (he : resetOldIndices k A=∅) : A=resetPair k := by
  apply Finset.Subset.antisymm _ hA
  intro i hi
  rcases i with _ | (_ | j)
  · simp [resetPair]
  · simp [resetPair]
  · have hj : j∈resetOldIndices k A := by simp [resetOldIndices,hi]
    rw [he] at hj
    exact (Finset.notMem_empty _ hj).elim

/-- All projections encountered by the actual reset obey the required signs,
including the final pair. No Gram, projection or sign certificate is assumed. -/
theorem reset_support_projection_signs (k : ℕ)
    (A : Finset (Option (Option (TerminalIndex k)))) (hA : resetPair k⊆A)
    {w : Option (Option (TerminalIndex k)) → ℝ} (hw : AffineProjectionOn (resetFamily k) A w) :
    (∀ i∈resetPair k,0<w i) ∧ (∀ i∈A,i∉resetPair k → w i<0) := by
  classical
  by_cases hI : (resetOldIndices k A).Nonempty
  · have hproj := (affineProjection_indexing_iff (resetFamily k)
      (subsetResetIndex (resetOldIndices k A)) (subsetResetIndex_injective _)
      A (subsetResetIndex_range k A hA) w).mpr hw
    have hsign := subset_reset_projection_signs k _ hI hproj
    constructor
    · intro i hi
      simp only [resetPair,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hsign.2.2
      · exact hsign.2.1
    · intro i hi hiP
      rcases i with _ | (_ | j)
      · simp [resetPair] at hiP
      · simp [resetPair] at hiP
      · exact hsign.1 ⟨j,by simp [resetOldIndices,hi]⟩
  · have he := resetOldIndices_empty k A hA (Finset.not_nonempty_iff_eq_empty.mp hI)
    subst A
    exact ⟨reset_pair_projection_positive k hw,fun _ hi hnot => (hnot hi).elim⟩

end
end SPLP.Simplex

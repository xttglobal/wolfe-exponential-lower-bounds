/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayGeometry
import SPLP.AffineProjectionExistence

namespace SPLP.Simplex
noncomputable section

def replayFamilyIndex (k : ℕ) : Option (Option (Coord k)) → Coord (k+1)
  | none => newSIndex k
  | some none => newRIndex k
  | some (some i) => padIndex k i

theorem replayFamilyIndex_injective (k : ℕ) : Function.Injective (replayFamilyIndex k) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) he
  · rfl
  · simp [replayFamilyIndex,newSIndex,newRIndex] at he
  · exact (padIndex_ne_last k _ _ he.symm).elim
  · simp [replayFamilyIndex,newSIndex,newRIndex] at he
  · rfl
  · exact (padIndex_ne_last k _ _ he.symm).elim
  · exact (padIndex_ne_last k _ _ he).elim
  · exact (padIndex_ne_last k _ _ he).elim
  · exact congrArg (fun i => some (some i)) ((padIndex_injective k) he)

theorem replayFamily_eq (k : ℕ) : replayFamily k=vertices (k+1) ∘ replayFamilyIndex k := by
  funext i
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · exact pad_vertices k i

theorem replayFamily_affineIndependent (k : ℕ) : AffineIndependent ℝ (replayFamily k) := by
  rw [replayFamily_eq]
  exact ((vertices_linearIndependent (k+1)).comp _ (replayFamilyIndex_injective k)).affineIndependent

/-- Every arbitrary actual projection on an old support with the pair
adjoined is a positive rescaling of an actual old projection. The equal
pair coefficients are strictly positive, even when old coefficients are
negative. This is a consequence of minimization, not a path invariant
assumed of the chosen projection. -/
theorem replay_projection_normalizes (k : ℕ) (A : Finset (Coord k)) (hA : A.Nonempty)
    (Z : Option (Option (Coord k)) → ℝ)
    (hZ : AffineProjectionOn (replayFamily k) (PairExtension.support A) Z) :
    ∃ (ρ : ℝ) (z : Coord k → ℝ),ρ∈Set.Ioo 0 1 ∧ AffineProjectionOn (vertices k) A z ∧
      Z=PairExtension.weights ρ z := by
  obtain ⟨u,hu⟩ := affineProjectionOn_exists (vertices k) A hA
  let ρ := replayScale k (weightedPoint (vertices k) A u)
  have hρ := replayScale_bounds k (affine_weights_norm_pos k A u hu.1)
  have he := affineProjectionOn_coefficients_unique (replayFamily k)
    (replayFamily_affineIndependent k) hZ (replay_projection k A u hu)
  let z : Coord k → ℝ := fun i => Z (some (some i))/ρ
  have hz : ∀ i∈A,z i=u i := by
    intro i hi
    have hh := he (some (some i)) ((PairExtension.old_mem A i).mpr hi)
    change Z (some (some i))=ρ*u i at hh
    change Z (some (some i))/ρ=u i
    apply (div_eq_iff (show ρ≠0 from hρ.1.ne')).mpr
    rw [hh,mul_comm]
  have hsum : ∑ i∈A,z i=1 := (Finset.sum_congr rfl hz).trans hu.1
  have hpoint : weightedPoint (vertices k) A z=weightedPoint (vertices k) A u :=
    Finset.sum_congr rfl (fun i hi => by rw [hz i hi])
  refine ⟨ρ,z,hρ,⟨hsum,?_⟩,?_⟩
  · simpa only [hpoint] using hu.2
  · funext i
    rcases i with _ | (_ | i)
    · exact he none (PairExtension.none_mem A)
    · exact he (some none) (PairExtension.pair_mem A)
    · change Z (some (some i))=ρ*(Z (some (some i))/ρ)
      exact (mul_div_cancel₀ _ hρ.1.ne').symm

end
end SPLP.Simplex

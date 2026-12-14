/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPadding
import SPLP.ResetDeletion
import SPLP.StarProjection
import SPLP.ProjectionReindex

namespace SPLP.Simplex
noncomputable section

/-- The reset support: s, p, and the zero-padded old terminal vertices. -/
def resetFamily (k : ℕ) : Option (Option (TerminalIndex k)) → Space (k+1) :=
  Reset.resetVertices (fun i => pad k (terminalVertex k i)) (p (Fin.last k)) (s (Fin.last k))

def resetFamilyIndex (k : ℕ) : Option (Option (TerminalIndex k)) → Coord (k+1)
  | none => some (Fin.last k,2)
  | some none => some (Fin.last k,0)
  | some (some i) => padIndex k (terminalMap k i)

theorem padIndex_injective (k : ℕ) : Function.Injective (padIndex k) := by
  rintro (_ | ⟨i,t⟩) (_ | ⟨j,s⟩) h <;> simp_all [padIndex,Fin.ext_iff]

theorem padIndex_ne_last (k : ℕ) (i : Coord k) (t : Fin 3) :
    padIndex k i≠some (Fin.last k,t) := by
  rcases i with _ | ⟨j,s⟩
  · simp [padIndex]
  · simp [padIndex,Fin.ext_iff,ne_of_lt j.isLt]

theorem resetFamilyIndex_injective (k : ℕ) : Function.Injective (resetFamilyIndex k) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) he
  · rfl
  · simp [resetFamilyIndex] at he
  · exact (padIndex_ne_last k _ _ he.symm).elim
  · simp [resetFamilyIndex] at he
  · rfl
  · exact (padIndex_ne_last k _ _ he.symm).elim
  · exact (padIndex_ne_last k _ _ he).elim
  · exact (padIndex_ne_last k _ _ he).elim
  · have h := (padIndex_injective k) he
    have hi := (terminalMap_injective k) h
    exact congrArg (fun i => some (some i)) hi

theorem resetFamily_eq (k : ℕ) : resetFamily k=vertices (k+1) ∘ resetFamilyIndex k := by
  funext i
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · exact pad_vertices k (terminalMap k i)

theorem resetFamily_linearIndependent (k : ℕ) : LinearIndependent ℝ (resetFamily k) := by
  rw [resetFamily_eq]
  exact (vertices_linearIndependent (k+1)).comp (resetFamilyIndex k) (resetFamilyIndex_injective k)

/-- The actual terminal subset supplies positive coefficients and every
stationarity and norm bound needed by the reset, with no geometric premises. -/
theorem terminal_subset_coefficients (k : ℕ) (I : Finset (TerminalIndex k)) (hI : I.Nonempty) :
    ∃ u : I → ℝ, (∀ i,0<u i) ∧ (∑ i,u i=1) ∧
      a k≤‖∑ i,u i • terminalVertex k i.val‖^2 ∧
      (∀ i : I,inner ℝ (terminalVertex k i.val) (∑ j,u j • terminalVertex k j.val)=
        ‖∑ j,u j • terminalVertex k j.val‖^2) := by
  let U : Set (Space k) := terminalVertex k '' (↑I : Set (TerminalIndex k))
  have hU : U.Nonempty := by
    obtain ⟨i,hi⟩ := hI
    exact ⟨terminalVertex k i,⟨i,hi,rfl⟩⟩
  have hsub : U⊆terminalSet k := by
    rintro _ ⟨i,_,rfl⟩
    rw [← terminalVertex_range]
    exact Set.mem_range_self i
  obtain ⟨z,hz,_,hq⟩ := terminal_subset_geometry k hU hsub
  have hc : IsCorralAt (maintainedSet (terminalVertex k) I) z := hz
  obtain ⟨w,hw,hs,he,_,_⟩ := hc.reindex (terminalVertex_affineIndependent k).injective
  let u : I → ℝ := fun i => w i.val
  have hsum : ∑ i,u i=1 := by simpa only [u,Finset.sum_coe_sort] using hs
  have hpoint : (∑ i,u i • terminalVertex k i.val)=z := by
    change (∑ i : I,w i.val • terminalVertex k i.val)=z
    rw [Finset.sum_coe_sort I (fun i => w i • terminalVertex k i)]
    exact he
  refine ⟨u,fun i => hw i.val i.property,hsum,?_,?_⟩
  · rwa [hpoint]
  · obtain ⟨κ,hκ,v,w,hr,_,_,_,_,hmem,hmin,_⟩ := hz
    have hn := affine_minimum_inner (affineSpan ℝ U) hmem hmin
    intro i
    rw [hpoint]
    apply hn
    apply subset_affineSpan ℝ U
    exact ⟨i.val,i.property,rfl⟩

/-- The canonical listing of an arbitrary old subset with the new p and s. -/
def subsetResetIndex {k : ℕ} (I : Finset (TerminalIndex k)) :
    Option (Option I) → Option (Option (TerminalIndex k))
  | none => none
  | some none => some none
  | some (some i) => some (some i.val)

theorem subsetResetIndex_injective {k : ℕ} (I : Finset (TerminalIndex k)) :
    Function.Injective (subsetResetIndex I) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) h
  · rfl
  · simp [subsetResetIndex] at h
  · simp [subsetResetIndex] at h
  · simp [subsetResetIndex] at h
  · rfl
  · simp [subsetResetIndex] at h
  · simp [subsetResetIndex] at h
  · simp [subsetResetIndex] at h
  · change some (some i.val)=some (some j.val) at h
    exact congrArg (fun i => some (some i)) (Subtype.ext (Option.some.inj (Option.some.inj h)))

def subsetResetFamily (k : ℕ) (I : Finset (TerminalIndex k)) : Option (Option I) → Space (k+1) :=
  resetFamily k ∘ subsetResetIndex I

theorem subsetResetFamily_eq (k : ℕ) (I : Finset (TerminalIndex k)) :
    subsetResetFamily k I=Reset.resetVertices (fun i : I => pad k (terminalVertex k i.val))
      (p (Fin.last k)) (s (Fin.last k)) := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

theorem subsetResetFamily_affineIndependent (k : ℕ) (I : Finset (TerminalIndex k)) :
    AffineIndependent ℝ (subsetResetFamily k I) :=
  ((resetFamily_linearIndependent k).comp _ (subsetResetIndex_injective I)).affineIndependent

end
end SPLP.Simplex

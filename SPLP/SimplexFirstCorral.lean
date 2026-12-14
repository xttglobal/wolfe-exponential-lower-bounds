/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetDeletion

namespace SPLP.Simplex
noncomputable section

def firstFamily (k : ℕ) : Option (TerminalIndex k) → Space (k+1) :=
  Reset.firstVertices (fun i => pad k (terminalVertex k i)) (p (Fin.last k))

def firstCorralWeights (k : ℕ) : Option (TerminalIndex k) → ℝ :=
  Reset.firstWeights (oldTerminalWeights k) (Reset.firstT (a k) (height (k+1)) (oscillation (k+1)))

def firstPoint (k : ℕ) : Space (k+1) :=
  (1-Reset.firstT (a k) (height (k+1)) (oscillation (k+1))) • pad k (optimum k)+
    Reset.firstT (a k) (height (k+1)) (oscillation (k+1)) • p (Fin.last k)

theorem firstFamily_eq (k : ℕ) : firstFamily k=resetFamily k ∘ some := by
  funext i
  rcases i with _ | i <;> rfl

theorem firstFamily_affineIndependent (k : ℕ) : AffineIndependent ℝ (firstFamily k) := by
  rw [firstFamily_eq]
  exact ((resetFamily_linearIndependent k).comp some (Option.some_injective _)).affineIndependent

theorem firstFamily_range (k : ℕ) : Set.range (firstFamily k)=
    insert (p (Fin.last k)) (pad k '' terminalSet k) := by
  ext x
  constructor
  · rintro ⟨(_ | i),rfl⟩
    · exact Set.mem_insert _ _
    · apply Set.mem_insert_of_mem
      refine ⟨terminalVertex k i,?_,rfl⟩
      rw [← terminalVertex_range]
      exact Set.mem_range_self i
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact ⟨none,hx.symm⟩
    · rw [← terminalVertex_range] at hy
      obtain ⟨i,rfl⟩ := hy
      exact ⟨some i,rfl⟩

theorem firstCorralWeights_point (k : ℕ) :
    (∑ i,firstCorralWeights k i • firstFamily k i)=firstPoint k := by
  rw [show (∑ i,firstCorralWeights k i • firstFamily k i)=
      (1-Reset.firstT (a k) (height (k+1)) (oscillation (k+1))) •
        (∑ i,oldTerminalWeights k i • pad k (terminalVertex k i))+
      Reset.firstT (a k) (height (k+1)) (oscillation (k+1)) • p (Fin.last k) from
    Reset.firstWeights_point _ _ _ _]
  rw [padded_terminal_combination]
  rfl

theorem firstCorralWeights_sum (k : ℕ) : ∑ i,firstCorralWeights k i=1 :=
  Reset.firstWeights_sum _ (oldTerminalWeights_sum k) _

theorem firstCorralWeights_pos (k : ℕ) : ∀ i,0<firstCorralWeights k i :=
  Reset.firstWeights_positive _ (oldTerminalWeights_pos k)
    (Reset.firstT_bounds (h := height (k+1)) (a_pos k) (a_le_one k) (parameter_slack k).2.2.2.2)

/-- The completed first corral on the actual printed construction. -/
theorem first_corral (k : ℕ) : IsCorralAt
    (insert (p (Fin.last k)) (pad k '' terminalSet k)) (firstPoint k) := by
  let v : TerminalIndex k → Space (k+1) := fun i => pad k (terminalVertex k i)
  have hvz (i : TerminalIndex k) : inner ℝ (v i) (∑ j,oldTerminalWeights k j • v j)=a k := by
    rw [show (∑ j,oldTerminalWeights k j • v j)=pad k (optimum k) from padded_terminal_combination k]
    exact (pad_inner k _ _).trans (terminalVertex_inner_optimum k i)
  have hvp (i : TerminalIndex k) : inner ℝ (v i) (p (Fin.last k))=a k/2 := by
    rw [pad_inner_new_p,terminalVertex_inner_optimum]
  have hc := Reset.first_transition_corral v (oldTerminalWeights k) (p (Fin.last k))
    (firstFamily_affineIndependent k) (a_pos k) (a_le_one k) (parameter_slack k).2.2.2.2
    (oldTerminalWeights_sum k) (oldTerminalWeights_pos k) hvz hvp (new_p_inner_self k)
  change IsCorralAt (Set.range (firstFamily k)) (∑ i,firstCorralWeights k i • firstFamily k i) at hc
  rwa [firstFamily_range,firstCorralWeights_point] at hc

theorem resetWarmWeights_sum (k : ℕ) : ∑ i,resetWarmWeights k i=1 :=
  Reset.resetWeights_sum _ (oldTerminalWeights_sum k) _ _

theorem resetWarmWeights_new_s (k : ℕ) : resetWarmWeights k none=0 := by
  dsimp [resetWarmWeights,Reset.resetWeights]
  ring

theorem resetWarmWeights_first (k : ℕ) (i : Option (TerminalIndex k)) :
    resetWarmWeights k (some i)=firstCorralWeights k i := by
  rcases i with _ | i <;> rfl

/-- The warm iterate used in the deletion theorem is exactly the completed
first corral, with the entering s coefficient initialized to zero. -/
theorem resetWarmWeights_point (k : ℕ) :
    weightedPoint (resetFamily k) Finset.univ (resetWarmWeights k)=firstPoint k := by
  change (∑ i,resetWarmWeights k i • resetFamily k i)=firstPoint k
  rw [Fintype.sum_option,resetWarmWeights_new_s,zero_smul,zero_add]
  simp only [resetWarmWeights_first]
  simpa only [firstFamily_eq,Function.comp_apply] using firstCorralWeights_point k

end
end SPLP.Simplex

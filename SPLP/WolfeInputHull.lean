/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeTerminalOptimality

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A major cycle keeps its output corral and point in the convex hull of
its actual supplied vertices, independently of the chosen deletions. -/
theorem WolfeMajorCycle.output_in_hull {o : E → E} {C C' S : Set E} {y y' : E} {n : ℕ}
    (run : WolfeMajorCycle o C y C' y' n) (hC : C ⊆ S) (ho : o y ∈ S) :
    C' ⊆ S ∧ y' ∈ convexHull ℝ S := by
  obtain ⟨_,ν,hν,hdec,p,w,B,u,hp,_,_,_,_,_,_,hminor,hB,hu⟩ := run
  have hmem (i : ν) : p i ∈ S := by
    have hi : p i ∈ insert (o y) C := hp ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact ho
    · exact hC hi
  constructor
  · rw [← hB]
    rintro x ⟨i,_,rfl⟩
    exact hmem i
  · have hs : (∑ i : B, u i.val) = 1 :=
      (Finset.sum_coe_sort B u).trans hminor.output_projection.1.1
    have hpoint : (∑ i : B, u i.val • p i.val) = y' :=
      (Finset.sum_coe_sort B (fun i => u i • p i)).trans hu
    exact mem_convexHull_of_exists_fintype (fun i : B => u i.val) (fun i : B => p i.val)
      (fun i => (hminor.output_projection.2 i.val i.property).le) hs (fun i => hmem i.val) hpoint

end
end SPLP

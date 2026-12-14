/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexMinorSolver

namespace SPLP.Simplex
noncomputable section
open AffineGramSolver

/-- Unit-cost upper bound for the exhaustive price scan, the norm dot
product and the final comparison. Values are stored between comparisons. -/
def oracleOperations (d M : ℕ) : ℕ := 2*d*M+M+2*d+1

/-- Ratios and their comparisons, coefficient updates, deletion scans,
and a reconstructed point; also covers the accepting projection case. -/
def minorOverhead (d M : ℕ) : ℕ := 10*(M+1)+2*d*M

/-- Recompute on each actual visited support, with its own solver size. -/
def correctionOperations {κ : Type} (d : ℕ) (path : List (Finset κ)) : ℕ :=
  ((path.map fun A => projectionOperations d (A.card-1)+minorOverhead d A.card)).sum

theorem internal_label_card (k : ℕ) {κ : Type} [Fintype κ]
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (hp : AffineIndependent ℝ p)
    (hrange : Set.range p ⊆ Set.range (wolfeVertices k)) : Fintype.card κ ≤ 3*k+2 := by
  have hmem (j : κ) : ∃ l, wolfeVertices k l=p j := hrange (Set.mem_range_self j)
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro a b hab
    apply hp.injective
    rw [← hf a, ← hf b, hab]
  have hc := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_option,coord_card] at hc
  exact hc

theorem minor_operations_polynomial (k M : ℕ) (hM : M ≤ 3*k+2) :
    projectionOperations (3*k+2) (M-1)+minorOverhead (3*k+2) M ≤ 11000*(k+1)^3 := by
  have hp := projection_operations_polynomial k (M-1) (by omega)
  have hh : minorOverhead (3*k+2) M ≤ 10*(3*k+3)+2*(3*k+2)*(3*k+2) := by
    unfold minorOverhead
    exact Nat.add_le_add (Nat.mul_le_mul_left 10 (by omega))
      (Nat.mul_le_mul_left (2*(3*k+2)) hM)
  calc
    _ ≤ 10000*(k+1)^3+(10*(3*k+3)+2*(3*k+2)*(3*k+2)) := Nat.add_le_add hp hh
    _ ≤ _ := by ring_nf; omega

theorem correction_operations_polynomial (k : ℕ) {κ : Type} [Fintype κ]
    (hκ : Fintype.card κ ≤ 3*k+2) (path : List (Finset κ)) :
    correctionOperations (3*k+2) path ≤ path.length*(11000*(k+1)^3) := by
  induction path with
  | nil => simp [correctionOperations]
  | cons A path ih =>
    have hh := minor_operations_polynomial k A.card (A.card_le_univ.trans hκ)
    simp only [correctionOperations,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

/-- The quartic estimate is for the actual path of a correction, whose
length is bounded by strict support loss, including zero ratio steps. -/
theorem correction_cycle_operations (k : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (hp : AffineIndependent ℝ p)
    (hrange : Set.range p ⊆ Set.range (wolfeVertices k))
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (hpath : CorrectionPath (AffineProjectionOn p) A w B u path) :
    oracleOperations (3*k+2) (3*k+2)+correctionOperations (3*k+2) path ≤ 50000*(k+1)^4 := by
  have hc := internal_label_card k p hp hrange
  have hlen : path.length ≤ 3*k+2 :=
    hpath.to_minor.projection_count.2.trans (A.card_le_univ.trans hc)
  have hh := correction_operations_polynomial k hc path
  calc
    _ ≤ oracleOperations (3*k+2) (3*k+2)+(3*k+2)*(11000*(k+1)^3) :=
      Nat.add_le_add_left (hh.trans (Nat.mul_le_mul_right _ hlen)) _
    _ ≤ _ := by unfold oracleOperations; ring_nf; omega

/-- Every actual major cycle admits its exact support path with a
quartic operation bound, for all valid entering and deletion policies. -/
theorem wolfe_major_cycle_operations (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m < N) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (p : κ → EuclideanSpace ℝ (Option (Coord k))) (w : κ → ℝ)
      (B : Finset κ) (u : κ → ℝ) (path : List (Finset κ)),
      path.length=run.minorCount m ∧
      CorrectionPath (AffineProjectionOn p) Finset.univ w B u path ∧
      Set.range p=insert (o (run.point m)) (run.corral m) ∧
      weightedPoint p Finset.univ w=run.point m ∧
      maintainedSet p B=run.corral (m+1) ∧ weightedPoint p B u=run.point (m+1) ∧
      oracleOperations (3*k+2) (3*k+2)+correctionOperations (3*k+2) path ≤ 50000*(k+1)^4 := by
  obtain ⟨_,κ,hκ,hdec,p,w,B,u,hrange,hp,_,_,hw,_,_,hminor,hB,hu⟩ := run.step m hm
  obtain ⟨path,hlen,hpath⟩ := hminor.exists_path
  refine ⟨κ,hκ,hdec,p,w,B,u,path,hlen,hpath,hrange,hw,hB,hu,?_⟩
  apply correction_cycle_operations k p hp _ hpath
  intro x hx
  rw [hrange] at hx
  rcases hx with hx | hx
  · rw [hx];exact (ho _).1
  · exact run.corral_subset_input (Set.mem_range_self i) (fun y => (ho y).1) hm.le hx

end
end SPLP.Simplex

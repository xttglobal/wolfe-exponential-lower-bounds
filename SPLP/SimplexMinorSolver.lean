/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexProjectionSolver
import SPLP.SimplexClearingRegisters
import SPLP.WolfeTerminalOptimality

namespace SPLP.Simplex
noncomputable section
open Encoding AffineGramSolver

/-- A solver certificate in the algorithm's own vertex labels. It includes
agreement with every permitted affine projection, not merely existence of
one favorable semantic projection. -/
def SupportSolverCertificate (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    {κ : Type} [DecidableEq κ] (p : κ → EuclideanSpace ℝ (Option (Coord k)))
    (A : Finset κ) : Prop :=
  ∃ (n : ℕ) (e : Option (Fin n) ≃ A)
    (P : Matrix (Fin (3*k+2)) (Option (Fin n)) ℤ) (z : κ → ℝ),
    n+1=A.card ∧ n ≤ 3*k+1 ∧
    (∀ r j, (P r j).natAbs ≤ 2^(5000*(k+1)^6)) ∧
    (∀ r j, (P r j : ℝ)=(D : ℝ)*p (e j).val (c r)) ∧
    AffineIndependent ℝ (intColumns P) ∧ AffineProjectionOn p A z ∧
    (∀ j, j ∉ A → z j=0) ∧
    (∀ v, AffineProjectionOn p A v →
      (∀ j, v (e j).val=weights P j) ∧
      (∀ r, (rationalPoint P D r : ℝ)=weightedPoint p A v (c r))) ∧
    (∀ q, ProjectionRegister P D q → rationalBits q ≤ 10000000*(k+1)^10) ∧
    projectionOperations (3*k+2) n ≤ 10000*(k+1)^3

theorem support_solver_certificate (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    (hD : 0 < D) (hDb : D ≤ 2^(5000*(k+1)^6))
    (hint : ∀ j, IntegerVectorBound ((D : ℝ) • wolfeVertices k j) (2^(5000*(k+1)^6)))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (hp : AffineIndependent ℝ p)
    (hrange : Set.range p ⊆ Set.range (wolfeVertices k)) (A : Finset κ) (hA : A.Nonempty) :
    SupportSolverCertificate k D c p A := by
  have hmem (j : κ) : ∃ l, wolfeVertices k l=p j := hrange (Set.mem_range_self j)
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro a b hab
    apply hp.injective
    rw [← hf a, ← hf b, hab]
  have hc := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_option,coord_card] at hc
  let n := A.card-1
  have hncard : n+1=A.card := by have h:=Finset.card_pos.mpr hA;dsimp [n];omega
  have hn : n ≤ 3*k+1 := by have h:=A.card_le_univ;omega
  have he : Fintype.card (Option (Fin n))=Fintype.card A := by
    simp only [Fintype.card_option,Fintype.card_fin,Fintype.card_coe];omega
  let e : Option (Fin n) ≃ A := Fintype.equivOfCardEq he
  have hv (j : κ) : IntegerVectorBound ((D : ℝ) • p j) (2^(5000*(k+1)^6)) := by
    rw [← hf j];exact hint (f j)
  obtain ⟨P,z,hP,hPinput,hind,hz,hproj,hzero,hpoint⟩ :=
    projection_on_support p hp A c e D _ hD (fun j _ => hv j)
  refine ⟨n,e,P,z,hncard,hn,hP,hPinput,hind,hproj,hzero,?_,?_,projection_operations_polynomial k n hn⟩
  · intro v hprojv
    have heq := affineProjectionOn_coefficients_unique p hp hproj hprojv
    refine ⟨fun j => (heq (e j).val (e j).property).symm.trans (hz j),?_⟩
    have hy : weightedPoint p A z=weightedPoint p A v := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [heq j hj]
    intro r
    rw [hpoint r,hy]
  · intro q hq
    exact (projection_register_bits P hind _ D hD hDb hP q hq).trans
      (projection_register_polynomial k n hn)

/-- One common integer dilation and coordinate order implement every
projection of every actual run, including arbitrary internal label types.
Every visited minor support is nonempty and is therefore covered. -/
theorem wolfe_run_minor_solver (k : ℕ) :
    ∃ (D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k)), 0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧ ClearingCertificate k D ∧
      ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
        IsVertexLinopt (wolfeVertices k) o →
      ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
        (m : ℕ), m < N →
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (p : κ → EuclideanSpace ℝ (Option (Coord k))),
        Set.range p=insert (o (run.point m)) (run.corral m) → AffineIndependent ℝ p →
      ∀ (A : Finset κ), A.Nonempty → SupportSolverCertificate k D c p A := by
  obtain ⟨D,hD,hDb,hverts,hclear⟩ := wolfe_integer_dilation_with_registers k
  have hc : Fintype.card (Fin (3*k+2))=Fintype.card (Option (Coord k)) := by
    rw [Fintype.card_fin,Fintype.card_option,coord_card]
  let c : Fin (3*k+2) ≃ Option (Coord k) := Fintype.equivOfCardEq hc
  refine ⟨D,c,hD,hDb,hclear,?_⟩
  intro o ho i N run m hm κ _ _ p hrange hp A hA
  apply support_solver_certificate k D c hD hDb hverts p hp _ A hA
  intro x hx
  rw [hrange] at hx
  rcases hx with hx | hx
  · rw [hx];exact (ho _).1
  · exact run.corral_subset_input (Set.mem_range_self i) (fun y => (ho y).1) hm.le hx

end
end SPLP.Simplex

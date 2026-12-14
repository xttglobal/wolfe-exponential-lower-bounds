/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineSolverTransport
import SPLP.SimplexIntegerDilation

namespace SPLP.AffineGramSolver
noncomputable section

theorem projectionExponent_mono_n (d L n N : ℕ) (h : n≤N) :
    projectionExponent d n L≤projectionExponent d N L := by
  unfold projectionExponent backSubstitutionExponent reconstructionExponent weightExponent coordinateExponent
  gcongr

end
end SPLP.AffineGramSolver

namespace SPLP.Simplex
noncomputable section
open Encoding AffineGramSolver

theorem projection_register_polynomial (k n : ℕ) (hn : n≤3*k+1) :
    4*projectionExponent (3*k+2) n (5000*(k+1)^6)+3≤10000000*(k+1)^10 := by
  have hm := projectionExponent_mono_n (3*k+2) (5000*(k+1)^6) n (3*k+1) hn
  calc
    _ ≤ 4*projectionExponent (3*k+2) (3*k+1) (5000*(k+1)^6)+3 := by omega
    _ ≤ _ := by
      unfold projectionExponent backSubstitutionExponent reconstructionExponent weightExponent coordinateExponent systemExponent
      ring_nf
      omega

theorem projection_operations_polynomial (k n : ℕ) (hn : n≤3*k+1) :
    projectionOperations (3*k+2) n≤10000*(k+1)^3 := by
  have hdim : 3*k+2+n+1≤6*(k+1) := by omega
  calc
    _ ≤ 20*(3*k+2+n+1)^3 := projectionOperations_le _ _
    _ ≤ 20*(6*(k+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdim _)
    _ ≤ _ := by ring_nf; omega

/-- One common dilation of the literal rational simplex works for every
nonempty maintained support. Each support is passed to the actual solver;
the returned coefficients and reconstructed point solve its original affine
projection, with a polynomial bound for every implementation register. -/
theorem wolfe_projection_solver (k : ℕ) :
    ∃ (D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k)),0<D ∧ D≤2^(5000*(k+1)^6) ∧
      ∀ (A : Finset (Option (Coord k))),A.Nonempty →
        ∃ (n : ℕ) (e : Option (Fin n) ≃ A)
          (P : Matrix (Fin (3*k+2)) (Option (Fin n)) ℤ) (w : Option (Coord k) → ℝ),
          n+1=A.card ∧ n≤3*k+1 ∧
          (∀ r j,(P r j).natAbs≤2^(5000*(k+1)^6)) ∧
          (∀ r j,(P r j : ℝ)=(D : ℝ)*wolfeVertices k (e j).val (c r)) ∧
          AffineIndependent ℝ (intColumns P) ∧
          (∀ j,w (e j).val=weights P j) ∧ AffineProjectionOn (wolfeVertices k) A w ∧
          (∀ i,i∉A → w i=0) ∧
          (∀ r,(rationalPoint P D r : ℝ)=weightedPoint (wolfeVertices k) A w (c r)) ∧
          (∀ z,ProjectionRegister P D z → rationalBits z≤10000000*(k+1)^10) ∧
          projectionOperations (3*k+2) n≤10000*(k+1)^3 := by
  have hc : Fintype.card (Fin (3*k+2))=Fintype.card (Option (Coord k)) := by
    rw [Fintype.card_fin,Fintype.card_option,coord_card]
  let c : Fin (3*k+2) ≃ Option (Coord k) := Fintype.equivOfCardEq hc
  obtain ⟨D,hD,hDb,hverts⟩ := wolfe_integer_dilation k
  refine ⟨D,c,hD,hDb,?_⟩
  intro A hA
  let n := A.card-1
  have hncard : n+1=A.card := by have h:=Finset.card_pos.mpr hA;dsimp [n];omega
  have hn : n≤3*k+1 := by
    have h := A.card_le_univ
    rw [Fintype.card_option,coord_card] at h
    omega
  have he : Fintype.card (Option (Fin n))=Fintype.card A := by simp only [Fintype.card_option,Fintype.card_fin,Fintype.card_coe];omega
  let e : Option (Fin n) ≃ A := Fintype.equivOfCardEq he
  obtain ⟨P,w,hP,hPinput,hind,hw,hproj,hzero,hpoint⟩ := projection_on_support (wolfeVertices k)
    (wolfeVertices_affineIndependent k) A c e D (2^(5000*(k+1)^6)) hD (fun i _ => hverts i)
  refine ⟨n,e,P,w,hncard,hn,hP,hPinput,hind,hw,hproj,hzero,hpoint,?_,projection_operations_polynomial k n hn⟩
  intro z hz
  exact (projection_register_bits P hind (5000*(k+1)^6) D hD hDb hP z hz).trans (projection_register_polynomial k n hn)

end
end SPLP.Simplex

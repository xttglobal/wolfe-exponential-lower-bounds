/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineReconstruction

namespace SPLP.AffineGramSolver
noncomputable section
open Matrix Encoding

def backSubstitutionExponent (d n L : ℕ) : ℕ :=
  2*coordinateExponent d n L+(n+1)*(2*coordinateExponent d n L+1)+1

def projectionExponent (d n L : ℕ) : ℕ :=
  systemExponent d L+2*coordinateExponent d n L+1+
    backSubstitutionExponent d n L+reconstructionExponent d n L

/-- The complete arithmetic of one projection after a common integer
dilation is supplied: system formation, both solve phases, and reconstruction. -/
inductive ProjectionRegister {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (D : ℕ) : ℚ → Prop
  | input (r : Fin d) (j : Option (Fin n)) : ProjectionRegister P D (P r j : ℚ)
  | scale : ProjectionRegister P D (D : ℚ)
  | construction (z : ℤ) (hz : ConstructionRegister P z) : ProjectionRegister P D (z : ℚ)
  | elimination (z : ℤ) (hz : z∈Bareiss.trace n (Bareiss.augment (gramSystem P) (rhsSystem P))) :
      ProjectionRegister P D (z : ℚ)
  | backSubstitution (t : ℕ) (ht : t≤n) (z : ℚ)
      (hz : BackSubstitution.Register (Bareiss.upper n (Bareiss.augment (gramSystem P) (rhsSystem P)))
        (Bareiss.transformedRhs n (Bareiss.augment (gramSystem P) (rhsSystem P))) t z) : ProjectionRegister P D z
  | reconstruction (z : ℚ) (hz : ReconstructionRegister P D z) : ProjectionRegister P D z

/-- A single explicit polynomial controls every projection-implementation
register. No semantic-output bound is substituted for either solver phase. -/
theorem projection_register_bits {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) (L D : ℕ) (hD : 0<D) (hDb : D≤2^L)
    (hb : ∀ r j,(P r j).natAbs≤2^L) (z : ℚ) (hz : ProjectionRegister P D z) :
    rationalBits z≤4*projectionExponent d n L+3 := by
  have hg := gramSystem_posDef P hP
  obtain ⟨hm,hr⟩ := system_bound P L hb
  have hL : L+3 ≤ 4*projectionExponent d n L+3 := by
    unfold projectionExponent systemExponent
    omega
  cases hz with
  | input r j =>
    have hh := Nat.add_le_add_right (log2_le_of_le_two_pow (hb r j)) 3
    have hh' : rationalBits (P r j : ℚ) ≤ L+3 := by
      simpa only [rationalBits,Rat.num_intCast,Rat.den_intCast,
        show Nat.log2 1=0 from rfl,Nat.add_zero] using hh
    exact hh'.trans hL
  | scale =>
    have hh := Nat.add_le_add_right (log2_le_of_le_two_pow hDb) 3
    have hh' : rationalBits (D : ℚ) ≤ L+3 := by
      simpa only [rationalBits,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,
        show Nat.log2 1=0 from rfl,Nat.add_zero] using hh
    exact hh'.trans hL
  | construction z hz =>
    exact (construction_bits P L hb z hz).trans (by unfold projectionExponent;omega)
  | elimination z hz =>
    have h := Bareiss.trace_register_bits n _ (systemExponent d L)
      (Bareiss.augment_bound (gramSystem P) (rhsSystem P) _ hm hr)
      (fun k hk => (Bareiss.augment_leading_pos _ _ hg k hk.le).ne') z hz
    apply h.trans
    rw [show 2*(n+1)*(n+systemExponent d L)+4=2*coordinateExponent d n L+4 by
      unfold coordinateExponent;ring]
    unfold projectionExponent
    omega
  | backSubstitution t ht z hz =>
    have h := Bareiss.backSubstitution_register_bits (gramSystem P) (rhsSystem P) hg
      (systemExponent d L) hm hr t ht z hz
    have he : 4*(2*((n+1)*(n+systemExponent d L))+(n+1)*
        ((n+1)*(n+systemExponent d L)+(n+1)*(n+systemExponent d L)+1)+1)+3=
          4*backSubstitutionExponent d n L+3 := by unfold backSubstitutionExponent coordinateExponent;ring
    rw [he] at h
    exact h.trans (by unfold projectionExponent;omega)
  | reconstruction z hz =>
    exact (reconstruction_bits P hP L D hD hDb hb z hz).trans (by unfold projectionExponent;omega)

/-- Literal operation count of the projection implementation. Dot products
are materialized, with one product and one addition per summand. -/
def projectionOperations (d n : ℕ) : ℕ :=
  d*n+d+2*d*n*n+2*d*n+Bareiss.solveOperations n+n+1+2*d*(n+1)+d

theorem projectionOperations_le (d n : ℕ) : projectionOperations d n≤20*(d+n+1)^3 := by
  have hs := Bareiss.solveOperations_le n
  unfold projectionOperations
  nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^2*n),Nat.zero_le (d*n^2),Nat.zero_le (n^3)]

theorem cycleProjectionOperations_le (d n : ℕ) :
    (n+1)*projectionOperations d n≤20*(d+n+1)^4 := by
  have h := Nat.mul_le_mul_left (n+1) (projectionOperations_le d n)
  calc
    _ ≤ (n+1)*(20*(d+n+1)^3) := h
    _ ≤ (d+n+1)*(20*(d+n+1)^3) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end
end SPLP.AffineGramSolver

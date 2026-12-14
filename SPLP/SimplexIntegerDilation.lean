/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexCoordinateEncoding
import SPLP.FiniteDenominatorClearing

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- One polynomial-size integer dilation clears every coordinate of the
literal printed simplex. This is not a replacement of its radius. -/
theorem wolfe_integer_dilation (k : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧
      ∀ i, IntegerVectorBound ((D : ℝ) • wolfeVertices k i) (2^(5000*(k+1)^6)) := by
  have hc : Fintype.card (Option (Coord k) × Option (Coord k)) = (3*k+2)^2 := by
    rw [Fintype.card_prod,Fintype.card_option,coord_card]
    ring
  obtain ⟨D,hD,hDb,M,hM⟩ := finite_denominator_clearing
    (x := fun ij : Option (Coord k) × Option (Coord k) => wolfeVertices k ij.1 ij.2)
    (H := 2^(400*(k+1)^4))
    (fun ij => wolfe_coordinate_fraction k ij.1 ij.2)
  have hexp : 400*(k+1)^4*((3*k+2)^2+1) ≤ 5000*(k+1)^6 := by
    ring_nf
    omega
  have hbound : (2^(400*(k+1)^4))^(Fintype.card (Option (Coord k) × Option (Coord k))+1) ≤
      2^(5000*(k+1)^6) := by
    rw [hc,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hDb' : D ≤ 2^(5000*(k+1)^6) := hDb.trans
    ((Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)).trans hbound)
  refine ⟨D,hD,hDb',?_⟩
  intro i
  refine ⟨fun j => M (i,j),fun j => ⟨((hM (i,j)).1).trans hbound,?_⟩⟩
  exact (hM (i,j)).2

end
end SPLP.Simplex

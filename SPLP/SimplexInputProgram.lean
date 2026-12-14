/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRadiusCost
import SPLP.RationalProgramTrace
import SPLP.SimplexCoordinateEncoding

namespace SPLP.Simplex.Program
noncomputable section
open RationalProgram Encoding

/-- Each literal input coordinate is evaluated from 0 and 1 by a finite expression. -/
def input (k : ℕ) : Option (Coord k) → Option (Coord k) → Expr
  | none, j => .neg (target k j)
  | some i, j => .sub (.mul (radius k) (.mul (weight k i) (lifted k i j))) (target k j)

def rationalInput (k : ℕ) (i j : Option (Coord k)) : ℚ := (input k i j).value

@[simp] theorem real_input (k : ℕ) (i j : Option (Coord k)) :
    (input k i j).real=wolfeVertices k i j := by
  cases i <;> simp [input,wolfeVertices,Anchor.vertices,nnlsColumns,Diagonal.columns,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.neg_apply]

theorem rationalInput_eq (k : ℕ) (i j : Option (Coord k)) :
    (rationalInput k i j : ℝ)=wolfeVertices k i j := real_input k i j

theorem valid_input (k : ℕ) (i j : Option (Coord k)) : (input k i j).Valid := by
  cases i with
  | none => exact valid_target _ _
  | some i => exact ⟨⟨valid_radius _,valid_weight _ _,valid_lifted _ _ _⟩,valid_target _ _⟩

theorem work_input (k : ℕ) (i j : Option (Coord k)) :
    (input k i j).work ≤ 20000000*(k+1)^6 := by
  cases i with
  | none => simp only [input,Expr.work,work_target];ring_nf;omega
  | some i =>
    have hr := work_radius k
    have hw := work_weight k i
    have hl := work_lifted k i j
    simp only [input,Expr.work,work_target]
    calc
      _ ≤ 10000000*(k+1)^6+400*(k+1)^4+500*(k+1)^2+3 := by omega
      _ ≤ _ := by ring_nf;omega

theorem construction_operations (k : ℕ) :
    (∑ i, ∑ j, (input k i j).trace.length) ≤ 200000000*(k+1)^8 := by
  have hc : Fintype.card (Option (Coord k))=3*k+2 := by rw [Fintype.card_option,coord_card]
  calc
    _ ≤ ∑ _i : Option (Coord k), ∑ _j : Option (Coord k), 20000000*(k+1)^6 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [Expr.trace_length]
      exact work_input k i j
    _ = (3*k+2)^2*(20000000*(k+1)^6) := by simp [hc];ring
    _ ≤ _ := by ring_nf;omega

theorem construction_intermediate_bits (k : ℕ) (i j : Option (Coord k)) (q : ℚ)
    (hq : q ∈ (input k i j).trace) : rationalBits q ≤ 80000000*(k+1)^6+3 := by
  have hb := Expr.trace_bits (input k i j) (valid_input k i j) q hq
  have hw := work_input k i j
  omega

theorem rationalInput_bits (k : ℕ) :
    (∀ i j, rationalBits (rationalInput k i j) ≤ 1600*(k+1)^4+3) ∧
    (∑ i, ∑ j, rationalBits (rationalInput k i j)) ≤ 15000*(k+1)^6 := by
  obtain ⟨Q,hQ,hb,ht⟩ := wolfe_rational_input k
  have he : Q=rationalInput k := by
    funext i j
    apply Rat.cast_injective (α := ℝ)
    exact (hQ i j).trans (rationalInput_eq k i j).symm
  simpa only [he] using And.intro hb ht

/-- Exact evaluation, safe divisions, total operations, construction registers,
and the sharper printed output encoding bound for the same rational input. -/
theorem construction_complete (k : ℕ) :
    (∀ i j, (rationalInput k i j : ℝ)=wolfeVertices k i j) ∧
    (∀ i j, (input k i j).Valid) ∧
    (∑ i, ∑ j, (input k i j).trace.length) ≤ 200000000*(k+1)^8 ∧
    (∀ i j q, q ∈ (input k i j).trace → rationalBits q ≤ 80000000*(k+1)^6+3) ∧
    (∀ i j, rationalBits (rationalInput k i j) ≤ 1600*(k+1)^4+3) ∧
    (∑ i, ∑ j, rationalBits (rationalInput k i j)) ≤ 15000*(k+1)^6 :=
  ⟨rationalInput_eq k,valid_input k,construction_operations k,
    construction_intermediate_bits k,(rationalInput_bits k).1,(rationalInput_bits k).2⟩

end
end SPLP.Simplex.Program

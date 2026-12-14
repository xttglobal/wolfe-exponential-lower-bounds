/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.EncodingBits
import SPLP.MatchingCounter
import SPLP.StarValues

namespace SPLP
noncomputable section

namespace Counter

def integerVertex (c b : ℕ) (S : Finset (Fin (b + 1))) (j : Fin (b + 1)) : ℤ :=
  if j ∈ S then -(c ^ (j.val + 1) : ℕ) else 1

theorem integerVertex_cast (c b : ℕ) (S : Finset (Fin (b + 1))) (j : Fin (b + 1)) :
    (integerVertex c b S j : ℝ) = vertex (widths (c : ℝ) b) S j := by
  by_cases hj : j ∈ S <;> simp [integerVertex, vertex, widths, width, hj]

theorem integerVertex_height {c : ℕ} (hc : 1 ≤ c) (b : ℕ)
    (S : Finset (Fin (b + 1))) (j : Fin (b + 1)) :
    (integerVertex c b S j).natAbs ≤ c ^ (j.val + 1) := by
  by_cases hj : j ∈ S
  · simp [integerVertex, hj]
  · simpa [integerVertex, hj] using one_le_pow₀ hc (n := j.val + 1)

theorem vertex_integer_bound {c : ℕ} (hc : 1 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    Encoding.IntegerVectorBound (vertex (widths (c : ℝ) b) S) (c ^ (b + 1)) := by
  refine ⟨integerVertex c b S, fun j => ⟨?_, integerVertex_cast c b S j⟩⟩
  exact (integerVertex_height hc b S j).trans (pow_le_pow_right₀ hc (by omega))

end Counter

namespace Matching

theorem vertex_integer_bound {c : ℕ} (hc : 1 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    Encoding.IntegerVectorBound (pointMap b (Counter.vertex (Counter.widths (c : ℝ) b) S))
      (c ^ (b + 1)) := by
  obtain ⟨a, ha⟩ := Counter.vertex_integer_bound hc b S
  refine ⟨Sum.elim a (fun j => -a j), ?_⟩
  intro i
  cases i with
  | inl j => simpa [pointMap] using ha j
  | inr j => simpa [pointMap] using ha j

theorem vertex_height_le_dimension {c : ℕ} (hc : 1 ≤ c) (b : ℕ) :
    c ^ (b + 1) ≤ c ^ Fintype.card (Fin (b + 1) ⊕ Fin (b + 1)) := by
  apply pow_le_pow_right₀ hc
  simp

end Matching

namespace Star

theorem vertex_integer_bound {c : ℕ} (hc : 2 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    Encoding.IntegerVectorBound (embedding (Counter.vertex (Counter.widths (c : ℝ) b) S))
      (2 * c ^ (b + 1)) := by
  let a := Counter.integerVertex c b S
  have hc1 : 1 ≤ c := by omega
  have hb : ∀ j, (a j).natAbs ≤ c ^ (j.val + 1) := Counter.integerVertex_height hc1 b S
  have hs : (∑ j : Fin (b + 1), c ^ (j.val + 1)) ≤ 2 * c ^ (b + 1) := by
    have h := (sum_powers_lt (c := (c : ℝ)) (by exact_mod_cast hc) (b + 1)).le
    exact_mod_cast h
  refine ⟨fun i => i.elim (∑ j, a j) (fun j => -a j), ?_⟩
  intro i
  cases i with
  | none =>
    constructor
    · exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hb j)).trans hs)
    · simp only [Option.elim_none, Int.cast_sum, embedding_none, total]
      exact Finset.sum_congr rfl (fun j _ => Counter.integerVertex_cast c b S j)
  | some j =>
    constructor
    · simp only [Option.elim_some, Int.natAbs_neg]
      exact ((hb j).trans (pow_le_pow_right₀ hc1 (show j.val + 1 ≤ b + 1 by omega))).trans (by omega)
    · simpa only [Option.elim_some, Int.cast_neg, embedding_some] using congrArg Neg.neg (Counter.integerVertex_cast c b S j)

theorem vertex_height_le_dimension {c : ℕ} (hc : 2 ≤ c) (b : ℕ) :
    2 * c ^ (b + 1) ≤ c ^ Fintype.card (Option (Fin (b + 1))) := by
  simp only [Fintype.card_option, Fintype.card_fin]
  conv_rhs => rw [pow_succ]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (c ^ (b + 1)) hc

end Star
end
end SPLP

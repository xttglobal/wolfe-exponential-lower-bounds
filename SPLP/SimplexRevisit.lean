/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAllStartCounts
import SPLP.WolfeRevisit

namespace SPLP.Simplex
noncomputable section

theorem all_start_count_exceeds_vertices {k : ℕ} (hk : 3 ≤ k)
    (i : Option (Coord k)) : Fintype.card (Option (Coord k)) < vertexStartCount k i := by
  have hp : ∀ r : ℕ, 3 * (3 + r) + 3 < 2 ^ ((3 + r) + 1) := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [show (3 + (r + 1)) + 1 = ((3 + r) + 1) + 1 by omega, pow_succ]
      omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hl := vertexStartCount_lower (3 + r) i
  rw [Fintype.card_option, coord_card]
  have hh := hp r
  omega

/-- Every vertex start revisits a previously generated, now absent vertex,
in every level k>=3 and under every legal internal deletion convention. -/
theorem wolfe_all_starts_revisit {k : ℕ} (hk : 3 ≤ k) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) :
    ∃ m n : ℕ, m < n ∧ n < N ∧ o (run.point m) = o (run.point n) ∧
      o (run.point n) ∉ run.corral n := by
  apply run.revisits_of_card_lt ho
  rw [wolfe_all_start_major_count k i ho run]
  exact all_start_count_exceeds_vertices hk i

end
end SPLP.Simplex

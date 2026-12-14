/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarGreedy
import SPLP.StarValues

namespace SPLP.Star
noncomputable section
open Counter

theorem vertex_extreme {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    embedding (vertex (widths c b) S) ∈ (basePolytope (setFunction c b)).extremePoints ℝ := by
  have hbox : box c b = Block.coordinateBox 1 (fun j : Fin (b + 1) => c ^ (j.val + 1)) 0 := by
    ext s
    apply forall_congr'
    intro j
    simp [widths, width]
  rw [basePolytope_eq_box_image]
  change embedding (vertex (widths c b) S) ∈ (embedding.toAffineMap '' box c b).extremePoints ℝ
  rw [extremePoints_affine_image _ embedding_injective, hbox,
    Block.coordinateBox_extremePoints _ _ _ (by
      intro j
      change 0 ≤ 1 + c ^ (j.val + 1)
      positivity)]
  refine ⟨vertex (widths c b) S, ?_, rfl⟩
  intro j
  change (1 - if j ∈ S then widths c b j else 0) = 0 / 2 - c ^ (j.val + 1) ∨
    (1 - if j ∈ S then widths c b j else 0) = 1 - 0 / 2
  by_cases hj : j ∈ S <;> simp [hj, widths, width]

theorem orderBased_wolfe_exact {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none) :
    Nonempty (WolfeRun (orderOracle c b tie) (embedding (vertex (widths c b) ∅)) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (orderOracle c b tie) (embedding (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = point c b m ∧ run.corral m = corral c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧ run.point N = 0 := by
  rw [orderOracle_eq c b tie hinj htie]
  exact wolfe_star_exact hc b

/-- The star lower bound on the literal base polytope, with arbitrary
permitted sorted greedy oracle and arbitrary center-first greedy start.
The separate rational encoding bound is not part of this declaration. -/
theorem star_counter {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    greedyVertex (setFunction c b) rank ∈ (basePolytope (setFunction c b)).extremePoints ℝ ∧
    (∀ y, orderOracle c b tie y ∈ basePolytope (setFunction c b) ∧
      ∀ z ∈ basePolytope (setFunction c b), inner ℝ (orderOracle c b tie y) y ≤ inner ℝ z y) ∧
    Nonempty (WolfeRun (orderOracle c b tie) (greedyVertex (setFunction c b) rank) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (orderOracle c b tie) (greedyVertex (setFunction c b) rank) N),
      N = 2 ^ b ∧
      (∀ t < N, orderOracle c b tie (run.point t) = embedding (vertex (widths c b) (entering b t))) ∧
      (∀ m ≤ N, run.point m = point c b m ∧ run.corral m = corral c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧ run.point N = 0 := by
  rw [greedy_start c b rank hrank hfirst]
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact hc b tie hinj htie
  refine ⟨vertex_extreme hc0 b ∅, orderOracle_minimizes hc0 b tie hinj htie, hex, ?_⟩
  intro N run
  obtain ⟨hN, hp, hn, hz⟩ := hall N run
  refine ⟨hN, ?_, hp, hn, hz⟩
  intro t ht
  rw [(hp t ht.le).1, orderOracle_eq c b tie hinj htie, oracle_point hc (by omega)]

theorem minimumNorm_unique {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (0 : Space (Fin (b + 1))) ∈ basePolytope (setFunction c b) ∧
    (∀ x ∈ basePolytope (setFunction c b), ‖(0 : Space (Fin (b + 1)))‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction c b), ‖x‖ ≤ ‖(0 : Space (Fin (b + 1)))‖ → x = 0) := by
  refine ⟨zero_mem_basePolytope hc b, ?_, ?_⟩
  · intro x _
    simp
  · intro x _ hx
    simpa using hx

end
end SPLP.Star

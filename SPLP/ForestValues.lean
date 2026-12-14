/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestInterior
import SPLP.StarValues

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def modularVector (F : OrientedGraph α ι) (A B : ι → ℝ) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun v => ∑ j, ((if v = F.head j then A j else 0) + if v = F.tail j then B j else 0))

omit [Fintype α] in
theorem modularVector_subset_sum (F : OrientedGraph α ι) (A B : ι → ℝ) (S : Finset α) :
    (∑ v ∈ S, modularVector F A B v) =
      ∑ j, ((if F.head j ∈ S then A j else 0) + if F.tail j ∈ S then B j else 0) := by
  change (∑ v ∈ S, ∑ j, ((if v = F.head j then A j else 0) + if v = F.tail j then B j else 0)) = _
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq']

omit [Fintype α] in
/-- The literal coverage-minus-modular expression in equation (forest). -/
theorem coverage_formula (F : OrientedGraph α ι) (A B : ι → ℝ) (S : Finset α) :
    setFunction F A B S =
      (∑ j, if F.tail j ∈ S ∨ F.head j ∈ S then A j + B j else 0) -
        ∑ v ∈ S, modularVector F A B v := by
  rw [modularVector_subset_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : F.tail j ∈ S <;> by_cases hb : F.head j ∈ S <;> simp [edgeValue, ha, hb]

def powersFunction {r : ℕ} (F : OrientedGraph α (Fin r)) (c : ℝ) : Finset α → ℝ :=
  setFunction F (fun _ => 1) (fun j => c ^ (j.val + 1))

omit [Fintype α] in
theorem powersFunction_integral {r : ℕ} (F : OrientedGraph α (Fin r)) (c : ℕ) (S : Finset α) :
    ∃ a : ℕ, powersFunction F (c : ℝ) S = a := by
  refine ⟨∑ j : Fin r, if F.tail j ∈ S then (if F.head j ∈ S then 0 else 1)
    else if F.head j ∈ S then c ^ (j.val + 1) else 0, ?_⟩
  simp [powersFunction, setFunction, edgeValue, Nat.cast_sum, Nat.cast_ite]

omit [Fintype α] in
theorem powersFunction_le_sum {r : ℕ} (F : OrientedGraph α (Fin r)) {c : ℝ} (hc : 1 ≤ c) (S : Finset α) :
    powersFunction F c S ≤ ∑ j : Fin r, c ^ (j.val + 1) := by
  unfold powersFunction setFunction
  apply Finset.sum_le_sum
  intro j _
  have hp : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ hc
  unfold edgeValue
  split_ifs <;> linarith

omit [Fintype α] in
theorem powersFunction_values {r : ℕ} (F : OrientedGraph α (Fin r)) {c : ℕ} (hc : 3 ≤ c) (S : Finset α) :
    ∃ a : ℕ, powersFunction F (c : ℝ) S = a ∧
      a ≤ ∑ j : Fin r, c ^ (j.val + 1) ∧ a < 2 * c ^ r := by
  obtain ⟨a, ha⟩ := powersFunction_integral F c S
  have hle := powersFunction_le_sum F (c := (c : ℝ)) (by exact_mod_cast (show 1 ≤ c by omega)) S
  have hlt := Star.sum_powers_lt (c := (c : ℝ)) (by exact_mod_cast (show 2 ≤ c by omega)) r
  rw [ha] at hle
  exact ⟨a, ha, by exact_mod_cast hle, by exact_mod_cast hle.trans_lt hlt⟩

theorem minimumNorm_unique (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) :
    (0 : EuclideanSpace ℝ α) ∈ basePolytope (setFunction F A B) ∧
    (∀ x ∈ basePolytope (setFunction F A B), ‖(0 : EuclideanSpace ℝ α)‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction F A B), ‖x‖ ≤ ‖(0 : EuclideanSpace ℝ α)‖ → x = 0) := by
  refine ⟨zero_mem_basePolytope F A B hA hB, ?_, ?_⟩
  · intro x _; simp
  · intro x _ hx; simpa using hx

end
end SPLP.Forest

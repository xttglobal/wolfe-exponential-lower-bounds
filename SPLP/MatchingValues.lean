/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GraphRunEncoding
import SPLP.InputEncoding

namespace SPLP.Matching
noncomputable section
open Encoding

theorem setFunction_integral (c b : ℕ) (S : Finset (Fin (b + 1) ⊕ Fin (b + 1))) :
    ∃ a : ℕ, setFunction (c : ℝ) b S = a := by
  refine ⟨∑ j : Fin (b + 1), if Sum.inl j ∈ S then (if Sum.inr j ∈ S then 0 else 1)
    else if Sum.inr j ∈ S then c ^ (j.val + 1) else 0, ?_⟩
  simp [setFunction, Block.setFunction, Block.value, Nat.cast_sum, Nat.cast_ite]

theorem setFunction_le_sum {c : ℝ} (hc : 1 ≤ c) (b : ℕ)
    (S : Finset (Fin (b + 1) ⊕ Fin (b + 1))) :
    setFunction c b S ≤ ∑ j : Fin (b + 1), c ^ (j.val + 1) := by
  unfold setFunction Block.setFunction
  apply Finset.sum_le_sum
  intro j _
  have hp : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ hc
  dsimp [Block.value]
  split_ifs <;> linarith

theorem setFunction_values_encoded {c : ℕ} (hc : 3 ≤ c) (b : ℕ)
    (S : Finset (Fin (b + 1) ⊕ Fin (b + 1))) :
    ∃ a : ℕ, setFunction (c : ℝ) b S = a ∧
      a ≤ ∑ j : Fin (b + 1), c ^ (j.val + 1) ∧ a < 2 * c ^ (b + 1) ∧
      (unsignedBits a : ℝ) < (b + 1 : ℕ) * Real.logb 2 c + 2 := by
  obtain ⟨a, ha⟩ := setFunction_integral c b S
  have hle := setFunction_le_sum (c := (c : ℝ)) (by exact_mod_cast (show 1 ≤ c by omega)) b S
  rw [ha] at hle
  have hlt := Star.sum_powers_lt (c := (c : ℝ)) (by exact_mod_cast (show 2 ≤ c by omega)) (b + 1)
  have hltN : a < 2 * c ^ (b + 1) := by exact_mod_cast hle.trans_lt hlt
  exact ⟨a, ha, by exact_mod_cast hle, hltN, unsignedBits_lt (by omega) hltN⟩

theorem minimumNorm_unique {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (0 : Space b) ∈ basePolytope (setFunction c b) ∧
    (∀ x ∈ basePolytope (setFunction c b), ‖(0 : Space b)‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction c b), ‖x‖ ≤ ‖(0 : Space b)‖ → x = 0) := by
  refine ⟨zero_mem_basePolytope hc b, ?_, ?_⟩
  · intro x _; simp
  · intro x _ hx; simpa using hx

/-- Basic properties, including the literal strict input-value bit bound
and the polynomial total length of the defining list of powers. -/
theorem family_properties {c : ℕ} (hc : 3 ≤ c) (b : ℕ) :
    (∀ S T, setFunction (c : ℝ) b (S ∪ T) + setFunction (c : ℝ) b (S ∩ T) ≤
      setFunction (c : ℝ) b S + setFunction (c : ℝ) b T) ∧
    setFunction (c : ℝ) b ∅ = 0 ∧ setFunction (c : ℝ) b Finset.univ = 0 ∧
    (∀ S, ∃ a : ℕ, setFunction (c : ℝ) b S = a ∧
      a ≤ ∑ j : Fin (b + 1), c ^ (j.val + 1) ∧ a < 2 * c ^ (b + 1) ∧
      (unsignedBits a : ℝ) < (b + 1 : ℕ) * Real.logb 2 c + 2) ∧
    (∑ j : Fin (b + 1), unsignedBits (c ^ (j.val + 1))) ≤ (c.log2 + 1) * (b + 1) ^ 2 + (b + 1) ∧
    (∀ S, setFunction (c : ℝ) b ∅ ≤ setFunction (c : ℝ) b S) ∧
    (0 : Space b) ∈ basePolytope (setFunction (c : ℝ) b) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖(0 : Space b)‖ ≤ ‖x‖) ∧
    (∀ x ∈ basePolytope (setFunction (c : ℝ) b), ‖x‖ ≤ ‖(0 : Space b)‖ → x = 0) := by
  have hc0 : (0 : ℝ) ≤ c := by positivity
  refine ⟨setFunction_submodular hc0 b, setFunction_empty _ _, setFunction_univ _ _,
    setFunction_values_encoded hc b, powers_total_bits c (b + 1), ?_, minimumNorm_unique hc0 b⟩
  intro S
  simpa only [setFunction_empty] using setFunction_nonneg hc0 b S

end
end SPLP.Matching

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PrescribedOrder
import SPLP.BaseRelabelling
import SPLP.MatchingTheorem
import SPLP.MatchingValues
import SPLP.StarTheorem

/-! The two integer-valued submodular minimization corollaries, for every
prescribed order. The family is changed only by an exhibited permutation of
its ground set; its defining powers and exact cycle counts are preserved. -/
namespace SPLP
noncomputable section
open scoped Classical

theorem logb_two_three_lt : Real.logb 2 3 < (8 : ℝ) / 5 := by
  have h := Real.logb_lt_logb (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num at h
  linarith

namespace Matching

/-- `cor:sfm`, including the prescribed-order quantifier and strict 0.8n
bound. The family has n=2(b+1); the count excludes initialization. -/
theorem sfm_corollary (b : ℕ) (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (ht : Function.Injective tie) :
    ∃ e : (Fin (b + 1) ⊕ Fin (b + 1)) ≃ (Fin (b + 1) ⊕ Fin (b + 1)),
      let f := Relabel.function e (setFunction 3 b)
      let start := Relabel.coordinates e (pointMap b (Counter.vertex (Counter.widths 3 b) ∅))
      Fintype.card (Fin (b + 1) ⊕ Fin (b + 1)) = 2 * (b + 1) ∧
      (∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) ∧
      (∀ S, ∃ a : ℕ, f S = a ∧
        (Encoding.unsignedBits a : ℝ) < Real.logb 2 3 * (2 * (b + 1 : ℕ)) / 2 + 2) ∧
      Real.logb 2 3 * (2 * (b + 1 : ℕ)) / 2 + 2 < (4 : ℝ) / 5 * (2 * (b + 1 : ℕ)) + 2 ∧
      (∑ j : Fin (b + 1), Encoding.unsignedBits (3 ^ (j.val + 1))) ≤
        2 * (b + 1) ^ 2 + (b + 1) ∧
      Relabel.ExecutionCertificate f tie start (2 ^ ((2 * (b + 1)) / 2 - 1)) := by
  obtain ⟨e, he⟩ := Relabel.exists_order_relabelling (Relabel.matchingOrder b) tie
    (Relabel.matchingOrder_injective b) ht
  have hinj : Function.Injective (tie ∘ e) := ht.comp e.injective
  have hlower : ∀ j, (tie ∘ e) (.inr j) < (tie ∘ e) (.inl j) :=
    fun j => (he _ _).mpr (Relabel.matchingOrder_lower b j)
  have hc : (3 : ℝ) ≤ 3 := le_rfl
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact hc b (tie ∘ e) hinj hlower
  have hcert : Relabel.ExecutionCertificate (setFunction 3 b) (tie ∘ e)
      (pointMap b (Counter.vertex (Counter.widths 3 b) ∅)) (2 ^ b) :=
    ⟨vertex_extreme (by norm_num) b ∅,
      orderOracle_minimizes (by norm_num) b (tie ∘ e) hinj hlower,
      hex, fun M run => (hall M run).1⟩
  refine ⟨e, ?_, Relabel.submodular e _ (setFunction_submodular (by norm_num) b),
    ?_, ?_, ?_, ?_⟩
  · simp; omega
  · intro S
    obtain ⟨a, ha, _, _, hbits⟩ := setFunction_values_encoded (c := 3) le_rfl b (S.image e.symm)
    refine ⟨a, ha, ?_⟩
    convert hbits using 1 <;> push_cast <;> ring
  · have hp : (0 : ℝ) < b + 1 := by positivity
    have h := mul_lt_mul_of_pos_right logb_two_three_lt hp
    push_cast
    nlinarith
  · simpa [show Nat.log2 3 = 1 from by decide] using Encoding.powers_total_bits 3 (b + 1)
  · have hn : 2 * (b + 1) / 2 - 1 = b := by omega
    rw [hn]
    exact Relabel.executionCertificate e _ tie _ _ hcert

end Matching
namespace Star

/-- `cor:starsfm`. The defining list contains exactly n-1 powers, and its
total binary length has an explicit quadratic bound. -/
theorem sfm_corollary (b : ℕ) (tie : Option (Fin (b + 1)) → ℕ)
    (ht : Function.Injective tie) :
    ∃ e : Option (Fin (b + 1)) ≃ Option (Fin (b + 1)),
      let f := Relabel.function e (setFunction 3 b)
      let start := Relabel.coordinates e (embedding (Counter.vertex (Counter.widths 3 b) ∅))
      Fintype.card (Option (Fin (b + 1))) = b + 2 ∧
      (∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) ∧
      (∀ S, ∃ a : ℕ, f S = a ∧ a < 2 * 3 ^ (b + 1)) ∧
      (∀ S, f S = if none ∈ S.image e.symm then ((b + 2 - S.card : ℕ) : ℝ)
        else ∑ j ∈ Finset.univ.filter (fun j : Fin (b + 1) => e (some j) ∈ S),
          (3 : ℝ) ^ (j.val + 1)) ∧
      (∑ j : Fin (b + 1), Encoding.unsignedBits (3 ^ (j.val + 1))) ≤
        2 * (b + 1) ^ 2 + (b + 1) ∧
      Relabel.ExecutionCertificate f tie start (2 ^ ((b + 2) - 2)) := by
  obtain ⟨e, he⟩ := Relabel.exists_order_relabelling (Relabel.starOrder b) tie
    (Relabel.starOrder_injective b) ht
  have hinj : Function.Injective (tie ∘ e) := ht.comp e.injective
  have hlower : ∀ j, (tie ∘ e) (some j) < (tie ∘ e) none :=
    fun j => (he _ _).mpr (Relabel.starOrder_lower b j)
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact (c := 3) le_rfl b (tie ∘ e) hinj hlower
  have hcert : Relabel.ExecutionCertificate (setFunction 3 b) (tie ∘ e)
      (embedding (Counter.vertex (Counter.widths 3 b) ∅)) (2 ^ b) :=
    ⟨vertex_extreme (by norm_num) b ∅,
      orderOracle_minimizes (by norm_num) b (tie ∘ e) hinj hlower,
      hex, fun M run => (hall M run).1⟩
  refine ⟨e, ?_, Relabel.submodular e _ (setFunction_submodular (by norm_num) b),
    ?_, ?_, ?_, ?_⟩
  · simp
  · intro S
    obtain ⟨a, ha⟩ := setFunction_integral 3 b (S.image e.symm)
    norm_num at ha
    refine ⟨a, ha, ?_⟩
    have h := (setFunction_value_bound (c := 3) le_rfl b (S.image e.symm)).2
    rw [ha] at h
    exact_mod_cast h
  · intro S
    simpa [Relabel.function, Finset.card_image_of_injective _ e.symm.injective, e.symm_apply_eq] using
      setFunction_eq_piecewise 3 b (S.image e.symm)
  · simpa [show Nat.log2 3 = 1 from by decide] using Encoding.powers_total_bits 3 (b + 1)
  · simpa only [Nat.add_sub_cancel] using Relabel.executionCertificate e _ tie _ _ hcert

end Star
end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBurstBound

namespace SPLP
noncomputable section
open scoped Classical

/-- A Boolean call classification whose consecutive unique blocks have
length at most b. No independence or stochastic hypothesis is involved. -/
def UniqueBlocksBounded (P : ℕ → Prop) (N b : ℕ) : Prop :=
  ∀ a L, a + L ≤ N → (∀ t < L, P (a + t)) → L ≤ b

theorem total_calls_of_bounded_blocks (P : ℕ → Prop) (N b : ℕ)
    (hblock : UniqueBlocksBounded P N b) :
    N ≤ (b + 1) * ((Finset.range N).filter (fun t => ¬ P t)).card + b := by
  revert hblock
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hblock
    let T := (Finset.range N).filter (fun t => ¬ P t)
    by_cases he : T = ∅
    · have hall : ∀ t < N, P (0 + t) := by
        intro t ht
        by_contra hn
        have hm : t ∈ T := by simpa [T] using And.intro ht hn
        rw [he] at hm
        exact Finset.notMem_empty _ hm
      have hb := hblock 0 N (by omega) hall
      change N ≤ (b + 1) * T.card + b
      rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add]
      exact hb
    · have hT := Finset.nonempty_iff_ne_empty.mpr he
      let r := T.max' hT
      have hrT : r ∈ T := Finset.max'_mem T hT
      have hr : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hrT).1
      have herase : T.erase r = (Finset.range r).filter (fun t => ¬ P t) := by
        ext t
        constructor
        · intro ht
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ht
          have hle := Finset.le_max' T t hm
          have hp := (Finset.mem_filter.mp hm).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle hne), hp⟩
        · intro ht
          obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
          have ht' := Finset.mem_range.mp ht
          refine Finset.mem_erase.mpr ⟨ne_of_lt ht', ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht'.trans hr), hp⟩
      have hcard := Finset.card_erase_add_one hrT
      rw [herase] at hcard
      have htrail : N - (r + 1) ≤ b := by
        apply hblock (r + 1) (N - (r + 1)) (by omega)
        intro t ht
        by_contra hn
        have hm : r + 1 + t ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
        have hh := Finset.le_max' T _ hm
        change r + 1 + t ≤ r at hh
        omega
      have hprev := ih r hr (fun a L ha hP => hblock a L (by omega) hP)
      change N ≤ (b + 1) * T.card + b
      rw [← hcard, Nat.mul_add, Nat.mul_one]
      omega

/-- The exact deterministic inequalities printed for total unique and tied
improving calls, once the actual execution supplies the burst bound. -/
theorem unique_tied_counts (P : ℕ → Prop) (N b : ℕ) (hblock : UniqueBlocksBounded P N b) :
    let U := ((Finset.range N).filter P).card
    let R := ((Finset.range N).filter (fun t => ¬ P t)).card
    U + R = N ∧ U ≤ b * (R + 1) ∧ ((N : ℝ) - b) / (b + 1) ≤ R := by
  dsimp only
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range N) P
  rw [Finset.card_range] at hsum
  have htotal := total_calls_of_bounded_blocks P N b hblock
  have hcount : ((Finset.range N).filter P).card ≤
      b * (((Finset.range N).filter (fun t => ¬ P t)).card + 1) := by
    nlinarith only [hsum, htotal]
  refine ⟨hsum, hcount, ?_⟩
  have hr : (N : ℝ) ≤ ((b : ℝ) + 1) *
      (((Finset.range N).filter (fun t => ¬ P t)).card : ℝ) + b := by exact_mod_cast htotal
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) + 1)).mpr
  nlinarith only [hr]

end
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FullCorrection
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Binary history certificates for the matching box.

Coordinates are indexed by `Fin (b + 1)`: Lean coordinate `r` is manuscript
coordinate `r + 1`, and the counter has `b = k - 1` bits. These results prove
the history argument of the full-correction section; the explicit corral
projection and its signs are proved separately.
-/

namespace SPLP
namespace Counter

/-- An earlier binary word has a zero at a position where the later one has a one.
The position can be chosen to be the most significant differing bit. -/
theorem exists_separating_bit {t m b : ℕ} (htm : t < m) (hm : m < 2 ^ b) :
    ∃ i < b, t.testBit i = false ∧ m.testBit i = true ∧
      ∀ j, i < j → t.testBit j = m.testBit j := by
  obtain ⟨i, hi, hhigh⟩ := Nat.exists_most_significant_bit
    (Nat.xor_ne_zero_iff.mpr htm.ne)
  have heq : ∀ j, i < j → t.testBit j = m.testBit j := by
    intro j hj
    have h := hhigh j hj
    rw [Nat.testBit_xor] at h
    cases ht : t.testBit j <;> cases hm' : m.testBit j <;> simp_all
  have hbits : t.testBit i = false ∧ m.testBit i = true := by
    rw [Nat.testBit_xor] at hi
    cases ht : t.testBit i <;> cases hm' : m.testBit i <;> simp_all
    exact (htm.asymm (Nat.lt_of_testBit i hm' ht (fun j hj => (heq j hj).symm))).elim
  refine ⟨i, ?_, hbits.1, hbits.2, heq⟩
  by_contra h
  have hp : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  have hf := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm hp)
  simp [hbits.2] at hf

/-- The one-bit set `B(m)`, in zero-based coordinates. -/
def ones (b m : ℕ) : Finset (Fin (b + 1)) :=
  Finset.univ.filter fun r => r.val ≠ 0 ∧ m.testBit (b - r.val) = true

/-- The entering set `E(t) = {1} ∪ G(t)` in manuscript coordinates. -/
def entering (b t : ℕ) : Finset (Fin (b + 1)) :=
  Finset.univ.filter fun r => r.val = 0 ∨ t.testBit (b - r.val) = false

/-- Every earlier entering set meets the current one-bit set. -/
theorem entering_inter_ones_nonempty {b t m : ℕ}
    (htm : t < m) (hm : m < 2 ^ b) :
    ((entering b t) ∩ (ones b m)).Nonempty := by
  obtain ⟨i, hi, ht, hm', _⟩ := exists_separating_bit htm hm
  let r : Fin (b + 1) := ⟨b - i, by omega⟩
  have hr : r.val ≠ 0 := by dsimp [r]; omega
  have hri : b - r.val = i := by dsimp [r]; omega
  refine ⟨r, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · simp [entering, hri, ht]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, by rw [hri, hm']⟩

/-- Finite-sum form of the history argument: the total positive mass is κ,
and the selected set includes an entry of size −κ. -/
theorem sum_nonpos_of_captures_negative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {κ : ℝ} {S : Finset ι}
    (hκ : (∑ r ∈ Finset.univ.filter (fun r => 0 < x r), x r) = κ)
    (hneg : ∃ r ∈ S, x r = -κ) :
    ∑ r ∈ S, x r ≤ 0 := by
  obtain ⟨r, hr, hxr⟩ := hneg
  have hbound : ∑ j ∈ S.erase r, x j ≤ κ := by
    calc
      ∑ j ∈ S.erase r, x j ≤ ∑ j ∈ S.erase r, max (x j) 0 :=
        Finset.sum_le_sum fun j _ => le_max_left _ _
      _ ≤ ∑ j : ι, max (x j) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => le_max_right _ _)
      _ = ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), x j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with h
        · exact max_eq_left (le_of_lt h)
        · exact max_eq_right (le_of_not_gt h)
      _ = κ := hκ
  have hsum := Finset.sum_erase_add S x hr
  linarith

/-- The binary history sum inequality, uniformly over every earlier oracle call. -/
theorem history_sum_nonpos {b m : ℕ} {x : Fin (b + 1) → ℝ} {κ : ℝ}
    (hm : m < 2 ^ b)
    (hpositive : (∑ r ∈ Finset.univ.filter (fun r => 0 < x r), x r) = κ)
    (hones : ∀ r ∈ ones b m, x r = -κ) :
    ∀ t < m, ∑ r ∈ entering b t, x r ≤ 0 := by
  intro t ht
  obtain ⟨r, hr⟩ := entering_inter_ones_nonempty ht hm
  exact sum_nonpos_of_captures_negative hpositive
    ⟨r, (Finset.mem_inter.mp hr).1, hones r (Finset.mem_inter.mp hr).2⟩

/-- The box vertex lowered on `S`, with arbitrary coordinate widths `d`. -/
def vertex {b : ℕ} (d : Fin (b + 1) → ℝ) (S : Finset (Fin (b + 1))) :
    EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.toLp 2 (fun r => 1 - if r ∈ S then d r else 0)

/-- All vertices generated strictly before completed counter value `m`. -/
def history {b : ℕ} (d : Fin (b + 1) → ℝ) (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin (b + 1))) :=
  {vertex d ∅} ∪ {v | ∃ t < m, v = vertex d (entering b t)}

/-- The manuscript residual identity, with stationarity against the start explicit. -/
theorem vertex_inner_sub {b : ℕ} (d : Fin (b + 1) → ℝ)
    (S : Finset (Fin (b + 1))) (y : EuclideanSpace ℝ (Fin (b + 1)))
    (hu : inner ℝ (vertex d ∅) y = ‖y‖ ^ 2) :
    inner ℝ (vertex d S) y - ‖y‖ ^ 2 = -(∑ r ∈ S, d r * y r) := by
  rw [← hu]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vertex,
    Finset.notMem_empty, if_false, sub_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  calc
    _ = ∑ r : Fin (b + 1), if r ∈ S then -(d r * y.ofLp r) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> ring
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Actual inner-product history certificate, from the counter's sign and
stationarity data. No history inequality is assumed. -/
theorem history_inner_certificate {b m : ℕ} (d : Fin (b + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin (b + 1))) {κ : ℝ}
    (hm : m < 2 ^ b)
    (hu : inner ℝ (vertex d ∅) y = ‖y‖ ^ 2)
    (hpositive : (∑ r ∈ Finset.univ.filter (fun r => 0 < d r * y r), d r * y r) = κ)
    (hones : ∀ r ∈ ones b m, d r * y r = -κ) :
    ∀ v ∈ history d m, ‖y‖ ^ 2 ≤ inner ℝ v y := by
  intro v hv
  rcases hv with hv | ⟨t, ht, rfl⟩
  · have : v = vertex d ∅ := hv
    rw [this, hu]
  · have hs := history_sum_nonpos hm hpositive hones t ht
    have hr := vertex_inner_sub d (entering b t) y hu
    linarith

end Counter
end SPLP

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteUniform

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bitWeight (b : ℝ) (v : Bool) : ℝ := if v = true then b else 1 - b

def weight (b : ℝ) (w : ι → Bool) : ℝ := ∏ i, bitWeight b (w i)

def expectation (b : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ w, weight b w * f w

def mass (b : ℝ) (P : (ι → Bool) → Prop) : ℝ := ∑ w, if P w then weight b w else 0

theorem sum_word_product (f : ι → Bool → ℝ) :
    (∑ w : ι → Bool, ∏ i, f i (w i)) = ∏ i, (f i false + f i true) := by
  have hh := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f
  rw [Fintype.piFinset_univ] at hh
  simpa only [Fintype.sum_bool, add_comm] using hh

theorem weight_nonneg {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (w : ι → Bool) : 0 ≤ weight b w := by
  apply Finset.prod_nonneg
  intro i _
  unfold bitWeight
  split_ifs <;> linarith

theorem sum_weight (b : ℝ) : (∑ w : ι → Bool, weight b w) = 1 := by
  unfold weight
  rw [sum_word_product]
  simp [bitWeight]

theorem expectation_product (b : ℝ) (f : ι → Bool → ℝ) :
    expectation b (fun w => ∏ i, f i (w i)) =
      ∏ i, ((1 - b) * f i false + b * f i true) := by
  unfold expectation weight
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_word_product (fun i v => bitWeight b v * f i v)]
  simp [bitWeight]

theorem expectation_const (b c : ℝ) : expectation b (fun _ : ι → Bool => c) = c := by
  rw [expectation, ← Finset.sum_mul, sum_weight, one_mul]

theorem mass_true (b : ℝ) : mass b (fun _ : ι → Bool => True) = 1 := by
  calc
    mass b (fun _ : ι → Bool => True) = ∑ w : ι → Bool, weight b w := by
      apply Finset.sum_congr rfl
      intro w _
      exact if_pos trivial
    _ = 1 := sum_weight b

theorem mass_congr (b : ℝ) (P Q : (ι → Bool) → Prop) (h : ∀ w, P w ↔ Q w) :
    mass b P = mass b Q := by
  unfold mass
  apply Finset.sum_congr rfl
  intro w _
  simp only [h w]

theorem mass_nonneg {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (P : (ι → Bool) → Prop) :
    0 ≤ mass b P := by
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact weight_nonneg hb hb1 w
  · exact le_rfl

theorem mass_mono {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) {P Q : (ι → Bool) → Prop}
    (h : ∀ w, P w → Q w) : mass b P ≤ mass b Q := by
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : P w
  · simp [hp, h w hp]
  · simp only [if_neg hp]
    split_ifs
    · exact weight_nonneg hb hb1 w
    · exact le_rfl

theorem mass_bool_split (b : ℝ) (P : (ι → Bool) → Prop) (bit : (ι → Bool) → Bool) :
    mass b P = mass b (fun w => P w ∧ bit w = true) + mass b (fun w => P w ∧ bit w = false) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w <;> cases hb : bit w <;> simp [hp, hb]

def flipAt (w : ι → Bool) (i : ι) : ι → Bool := Function.update w i (!(w i))

@[simp] theorem flipAt_self (w : ι → Bool) (i : ι) : flipAt w i i = !(w i) := by
  simp [flipAt]

theorem flipAt_other (w : ι → Bool) (i j : ι) (h : j ≠ i) : flipAt w i j = w j := by
  simp [flipAt, h]

theorem flipAt_twice (w : ι → Bool) (i : ι) : flipAt (flipAt w i) i = w := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [flipAt_other, hj]

def erasedWeight (b : ℝ) (w : ι → Bool) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, bitWeight b (w j)

theorem weight_split (b : ℝ) (w : ι → Bool) (i : ι) :
    weight b w = erasedWeight b w i * bitWeight b (w i) := by
  exact (Finset.prod_erase_mul Finset.univ (fun j => bitWeight b (w j)) (Finset.mem_univ i)).symm

theorem erasedWeight_flip (b : ℝ) (w : ι → Bool) (i : ι) :
    erasedWeight b (flipAt w i) i = erasedWeight b w i := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [flipAt_other w i j (Finset.mem_erase.mp hj).1]

/-- Exact balance of the two weights; valid without dividing by b or 1-b. -/
theorem weight_flip_balance (b : ℝ) (w : ι → Bool) (i : ι) (hi : w i = true) :
    (1 - b) * weight b w = b * weight b (flipAt w i) := by
  rw [weight_split b w i, weight_split b (flipAt w i) i, erasedWeight_flip, flipAt_self]
  simp [hi, bitWeight]
  ring

end
end SPLP.FiniteCoins

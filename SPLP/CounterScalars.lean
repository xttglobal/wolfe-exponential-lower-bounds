/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Scalar estimates of Lemma `lem:cpscalar`.
Indices in this module follow the manuscript (starting at one).
The geometric estimates hold for real `c ≥ 3`, hence also for every integer
parameter in the construction.
-/

namespace SPLP.Counter

set_option pp.proofs false

def width (c : ℝ) (r : ℕ) : ℝ := 1 + c ^ r

/-- The tail-separation inequality (T), including all allowed real parameters. -/
theorem tail_separation {c : ℝ} (hc : 3 ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    1 < c ^ r * (c - 2) := by
  have hp : c ≤ c ^ r := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ c by linarith) hr)
  nlinarith

/-- The cubic master inequality (M). -/
theorem master_cubic_pos {c : ℝ} (hc : 3 ≤ c) :
    0 < c ^ 3 - 2 * c ^ 2 - 2 * c - 1 := by
  have h : 0 ≤ (c - 3) ^ 2 * (c + 4) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- The geometric-tail bound is strictly smaller than the current reciprocal width. -/
theorem tail_bound_lt_inv_width {c : ℝ} (hc : 3 ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    (c ^ r)⁻¹ / (c - 1) < (width c r)⁻¹ := by
  have hcpos : 0 < c := by linarith
  have hp : 0 < c ^ r := pow_pos hcpos _
  have hd : 0 < width c r := by unfold width; positivity
  have ht := tail_separation hc hr
  rw [inv_eq_one_div, inv_eq_one_div, div_div]
  apply (one_div_lt_one_div (mul_pos hp (by linarith)) hd).mpr
  unfold width
  nlinarith

/-- Uniform bound on the normalized width appearing in the master estimate. -/
theorem normalized_width_bounds {c : ℝ} (hc : 3 ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    1 < width c r * (c ^ r)⁻¹ ∧ width c r * (c ^ r)⁻¹ ≤ 1 + c⁻¹ := by
  have hp : 0 < c ^ r := pow_pos (by linarith) _
  have hcp : c ≤ c ^ r := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ c by linarith) hr)
  have heq : width c r * (c ^ r)⁻¹ = 1 + (c ^ r)⁻¹ := by
    unfold width
    field_simp
    ring
  rw [heq]
  constructor
  · have : 0 < (c ^ r)⁻¹ := inv_pos.mpr hp
    linarith
  · gcongr

/-- The full algebraic master estimate, with its explicit positive lower bound. -/
theorem master_estimate {c ρ : ℝ} (hc : 3 ≤ c)
    (hρ : 0 ≤ ρ) (hρle : ρ ≤ 1 + c⁻¹) :
    (c ^ 3 - 2 * c ^ 2 - 2 * c - 1) / (c ^ 2 * (c - 1)) ≤
      1 - ρ / (c - 1) - ρ ^ 2 / (c ^ 2 - 1) ∧
    0 < (c ^ 3 - 2 * c ^ 2 - 2 * c - 1) / (c ^ 2 * (c - 1)) := by
  have hc0 : c ≠ 0 := by linarith
  have hc1 : c - 1 ≠ 0 := by linarith
  have hc2 : c ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : 0 < c ^ 2 - 1 := by nlinarith
  have hi : 0 < c⁻¹ := inv_pos.mpr (by linarith)
  have hid :
      1 - (1 + c⁻¹) / (c - 1) - (1 + c⁻¹) ^ 2 / (c ^ 2 - 1) =
      (c ^ 3 - 2 * c ^ 2 - 2 * c - 1) / (c ^ 2 * (c - 1)) := by
    field_simp
    ring
  constructor
  · rw [← hid]
    have h1 := div_le_div_of_nonneg_right hρle (show 0 ≤ c - 1 by linarith)
    have h2 := div_le_div_of_nonneg_right
      (show ρ ^ 2 ≤ (1 + c⁻¹) ^ 2 by nlinarith) (le_of_lt hden)
    linarith
  · exact div_pos (master_cubic_pos hc) (mul_pos (sq_pos_of_ne_zero hc0) (by linarith))

/-- Exact geometric majorant for both finite and infinite tails. -/
theorem hasSum_reciprocal_power_tail {c : ℝ} (hc : 1 < c) (r : ℕ) :
    HasSum (fun n : ℕ => (c ^ (r + 1 + n))⁻¹) ((c ^ r)⁻¹ / (c - 1)) := by
  have hcpos : 0 < c := by linarith
  have hci : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  have hg := (hasSum_geometric_of_lt_one (le_of_lt (inv_pos.mpr hcpos)) hci).mul_left
    ((c ^ (r + 1))⁻¹)
  convert! hg using 1
  · funext n
    simp [pow_add, inv_pow]
    ring
  · rw [pow_succ]
    field_simp

/-- Infinite versions of scalar estimates (1) and (2), in one statement for
every positive integral power of the reciprocal width. -/
theorem reciprocal_width_power_tail {c : ℝ} (hc : 1 < c) (r : ℕ)
    {p : ℕ} (hp : 0 < p) :
    Summable (fun n : ℕ => ((width c (r + 1 + n)) ^ p)⁻¹) ∧
    (∑' n : ℕ, ((width c (r + 1 + n)) ^ p)⁻¹) <
      ((c ^ p) ^ r)⁻¹ / (c ^ p - 1) := by
  have hcpos : 0 < c := by linarith
  have hcp : 1 < c ^ p := one_lt_pow₀ hc (by omega)
  have hg := hasSum_reciprocal_power_tail hcp r
  have hnonneg : ∀ n : ℕ, 0 ≤ ((width c (r + 1 + n)) ^ p)⁻¹ := by
    intro n
    unfold width
    positivity
  have hlt : ∀ n : ℕ,
      ((width c (r + 1 + n)) ^ p)⁻¹ < ((c ^ p) ^ (r + 1 + n))⁻¹ := by
    intro n
    have heq : (c ^ p) ^ (r + 1 + n) = (c ^ (r + 1 + n)) ^ p := by
      simp only [← pow_mul, Nat.mul_comm p]
    rw [heq]
    apply (inv_lt_inv₀ (by unfold width; positivity)
      (pow_pos (pow_pos hcpos _) _)).mpr
    apply pow_lt_pow_left₀ (by unfold width; linarith) (pow_pos hcpos _).le (by omega)
  have hs := Summable.of_nonneg_of_le hnonneg (fun n => (hlt n).le) hg.summable
  refine ⟨hs, ?_⟩
  rw [← hg.tsum_eq]
  exact Summable.tsum_lt_tsum (fun n => (hlt n).le) (hlt 0) hs hg.summable

/-- Finite tails, allowing any subset of the later coordinates (including empty). -/
theorem reciprocal_width_power_sum_lt {c : ℝ} (hc : 1 < c) (r : ℕ)
    {p : ℕ} (hp : 0 < p) (S : Finset ℕ) :
    (∑ n ∈ S, ((width c (r + 1 + n)) ^ p)⁻¹) <
      ((c ^ p) ^ r)⁻¹ / (c ^ p - 1) := by
  obtain ⟨hs, hlt⟩ := reciprocal_width_power_tail hc r hp
  apply lt_of_le_of_lt (hs.sum_le_tsum S ?_) hlt
  intro n _
  unfold width
  positivity

/-- The finite-tail estimate in manuscript indices, for every subset of `β > r`. -/
theorem reciprocal_width_power_sum_lt_of_gt {c : ℝ} (hc : 1 < c) (r : ℕ)
    {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (hS : ∀ j ∈ S, r < j) :
    (∑ j ∈ S, ((width c j) ^ p)⁻¹) < ((c ^ p) ^ r)⁻¹ / (c ^ p - 1) := by
  have hsum : (∑ j ∈ S, ((width c j) ^ p)⁻¹) =
      ∑ n ∈ S.image (fun j => j - (r + 1)), ((width c (r + 1 + n)) ^ p)⁻¹ := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have heq : r + 1 + (j - (r + 1)) = j := by have := hS j hj; omega
      rw [heq]
    · intro i hi j hj hij
      dsimp at hij
      have := hS i hi
      have := hS j hj
      omega
  rw [hsum]
  exact reciprocal_width_power_sum_lt hc r hp _

/-- `D_s` in the manuscript. -/
def prefixWidth (c : ℝ) (s : ℕ) : ℝ := ∑ j ∈ Finset.range s, width c (j + 1)

/-- `Q_s` in the manuscript. -/
def prefixWidthSq (c : ℝ) (s : ℕ) : ℝ := ∑ j ∈ Finset.range s, (width c (j + 1)) ^ 2

theorem width_pos {c : ℝ} (hc : 0 ≤ c) (r : ℕ) : 0 < width c r := by
  unfold width
  positivity

theorem width_mono {c : ℝ} (hc : 1 ≤ c) {r s : ℕ} (hrs : r ≤ s) :
    width c r ≤ width c s := by
  unfold width
  exact add_le_add_right (pow_le_pow_right₀ hc hrs) _

theorem prefixWidth_pos {c : ℝ} (hc : 0 ≤ c) {s : ℕ} (hs : 0 < s) :
    0 < prefixWidth c s := by
  unfold prefixWidth
  exact Finset.sum_pos (fun j _ => width_pos hc _) ⟨0, Finset.mem_range.mpr hs⟩

theorem prefixWidthSq_pos {c : ℝ} (hc : 0 ≤ c) {s : ℕ} (hs : 0 < s) :
    0 < prefixWidthSq c s := by
  unfold prefixWidthSq
  exact Finset.sum_pos (fun j _ => sq_pos_of_pos (width_pos hc _))
    ⟨0, Finset.mem_range.mpr hs⟩

/-- Scalar estimate (3), with the ratio and both lower bounds. -/
theorem prefix_square_bounds {c : ℝ} (hc : 3 ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    prefixWidthSq c s ≤ width c s * prefixWidth c s ∧
    (width c s)⁻¹ ≤ prefixWidth c s / prefixWidthSq c s ∧
    (1 + c) * prefixWidth c s ≤ prefixWidthSq c s ∧
    4 * prefixWidth c s ≤ (1 + c) * prefixWidth c s := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hup : prefixWidthSq c s ≤ width c s * prefixWidth c s := by
    unfold prefixWidthSq prefixWidth
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := width_mono hc1 (show j + 1 ≤ s by simpa using hj)
    nlinarith [width_pos hc0 (j + 1)]
  refine ⟨hup, ?_, ?_, ?_⟩
  · have hQ := prefixWidthSq_pos hc0 (show 0 < s by omega)
    have hd := width_pos hc0 s
    rw [inv_eq_one_div, div_le_div_iff₀ hd hQ]
    nlinarith
  · unfold prefixWidthSq prefixWidth
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := width_mono hc1 (show 1 ≤ j + 1 by omega)
    simp only [width, pow_one] at h
    have hp := width_pos hc0 (j + 1)
    unfold width at *
    nlinarith
  · exact mul_le_mul_of_nonneg_right (by linarith)
      (le_of_lt (prefixWidth_pos hc0 (by omega)))

/-- Scalar estimate (4), also including the empty prefix `D₀ = 0`. -/
theorem prefixWidth_lt_next {c : ℝ} (hc : 3 ≤ c) (s : ℕ) :
    prefixWidth c s < width c (s + 1) := by
  induction s with
  | zero => simpa [prefixWidth] using width_pos (show 0 ≤ c by linarith) 1
  | succ s ih =>
    have hstep : prefixWidth c (s + 1) = prefixWidth c s + width c (s + 1) := by
      simp [prefixWidth, Finset.sum_range_succ]
    rw [hstep]
    have ht := tail_separation hc (show 1 ≤ s + 1 by omega)
    unfold width at *
    rw [pow_succ c (s + 1)]
    nlinarith

/-- All five parts of manuscript Lemma `lem:cpscalar`.

Finite tails are quantified over arbitrary subsets of the later coordinates;
the infinite tails use `β = r + 1 + n`. Thus neither infinite summation nor
the empty finite-tail case is dropped. Natural powers and inverses express
the manuscript's `c⁻ʳ` and `c⁻²ʳ`. The real-parameter statement includes every
integer parameter required by the paper.
-/
theorem scalar_estimates {c : ℝ} (hc : 3 ≤ c) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∀ S : Finset ℕ, (∀ j ∈ S, r < j) →
      (∑ j ∈ S, (width c j)⁻¹) < (c ^ r)⁻¹ / (c - 1)) ∧
    (∑' n : ℕ, (width c (r + 1 + n))⁻¹) < (c ^ r)⁻¹ / (c - 1) ∧
    (c ^ r)⁻¹ / (c - 1) < (width c r)⁻¹ ∧
    (∀ S : Finset ℕ, (∀ j ∈ S, r < j) →
      (∑ j ∈ S, ((width c j) ^ 2)⁻¹) < (c ^ (2 * r))⁻¹ / (c ^ 2 - 1)) ∧
    (∑' n : ℕ, ((width c (r + 1 + n)) ^ 2)⁻¹) <
      (c ^ (2 * r))⁻¹ / (c ^ 2 - 1) ∧
    (prefixWidthSq c s ≤ width c s * prefixWidth c s ∧
      (width c s)⁻¹ ≤ prefixWidth c s / prefixWidthSq c s ∧
      (1 + c) * prefixWidth c s ≤ prefixWidthSq c s ∧
      4 * prefixWidth c s ≤ (1 + c) * prefixWidth c s) ∧
    (prefixWidth c s < width c (s + 1) ∧ prefixWidth c (s - 1) < width c s ∧
      prefixWidth c 0 = 0) ∧
    (let ρ := width c r * (c ^ r)⁻¹
     1 < ρ ∧ ρ ≤ 1 + c⁻¹ ∧
       (c ^ 3 - 2 * c ^ 2 - 2 * c - 1) / (c ^ 2 * (c - 1)) ≤
         1 - ρ / (c - 1) - ρ ^ 2 / (c ^ 2 - 1) ∧
       0 < (c ^ 3 - 2 * c ^ 2 - 2 * c - 1) / (c ^ 2 * (c - 1))) := by
  have hc1 : 1 < c := by linarith
  refine ⟨?_, ?_, tail_bound_lt_inv_width hc hr, ?_, ?_, prefix_square_bounds hc hs,
    ⟨prefixWidth_lt_next hc s, ?_, by simp [prefixWidth]⟩, ?_⟩
  · intro S hS
    simpa using reciprocal_width_power_sum_lt_of_gt hc1 r (p := 1) (by decide) S hS
  · simpa using (reciprocal_width_power_tail hc1 r (p := 1) (by decide)).2
  · intro S hS
    simpa [← pow_mul] using
      reciprocal_width_power_sum_lt_of_gt hc1 r (p := 2) (by decide) S hS
  · simpa [← pow_mul] using (reciprocal_width_power_tail hc1 r (p := 2) (by decide)).2
  · simpa [Nat.sub_add_cancel hs] using prefixWidth_lt_next hc (s - 1)
  · obtain ⟨hlo, hhi⟩ := normalized_width_bounds hc hr
    exact ⟨hlo, hhi, master_estimate hc (by linarith) hhi⟩

end SPLP.Counter

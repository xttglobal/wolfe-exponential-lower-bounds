/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioSplit
import SPLP.RatioPolynomialCertificate

namespace SPLP.RatioCertificate
open Counter
noncomputable section

def bitIndicator (B : Finset ℕ) (i : ℕ) : ℤ := if i ∈ B then 1 else 0

theorem bitIndicator_binary (B : Finset ℕ) (i : ℕ) :
    bitIndicator B i = 0 ∨ bitIndicator B i = 1 := by
  by_cases h : i ∈ B <;> simp [bitIndicator, h]

def intervalMoment (w : ℕ → ℤ) (lo hi p : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc lo hi, (w i : ℝ)/(width 3 i)^p

theorem moment_indicator (B S : Finset ℕ) (p : ℕ) :
    (∑ i ∈ S.filter (· ∈ B), ((width 3 i)^p)⁻¹) =
      ∑ i ∈ S, (bitIndicator B i : ℝ)/(width 3 i)^p := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ B <;> simp [bitIndicator, h]

theorem prefix_filter_indicator {B : Finset ℕ} {q r k : ℕ}
    (hB : ∀ i ∈ B, q < i ∧ i ≤ k) (hr : r ≤ k) (hrB : r ∉ B) :
    B.filter (· ≤ r) = (Finset.Icc (q+1) (r-1)).filter (· ∈ B) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hir⟩
    have := hB i hi
    have : i ≠ r := by rintro rfl; exact hrB hi
    exact ⟨by omega, hi⟩
  · rintro ⟨⟨hqi, hir⟩, hi⟩
    have := hB i hi
    exact ⟨hi, by omega⟩

theorem tail_filter_indicator {B : Finset ℕ} {q r k : ℕ}
    (hB : ∀ i ∈ B, q < i ∧ i ≤ k) :
    B.filter (r < ·) = (Finset.Icc (r+1) k).filter (· ∈ B) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hir⟩
    have := hB i hi
    exact ⟨by omega, hi⟩
  · rintro ⟨⟨hri, _⟩, hi⟩
    exact ⟨hi, by omega⟩

theorem prefix_moments {B : Finset ℕ} {q r k : ℕ}
    (hB : ∀ i ∈ B, q < i ∧ i ≤ k) (hr : r ≤ k) (hrB : r ∉ B) :
    reciprocalSum 3 (B.filter (· ≤ r)) = intervalMoment (bitIndicator B) (q+1) (r-1) 1 ∧
    reciprocalSqSum 3 (B.filter (· ≤ r)) = intervalMoment (bitIndicator B) (q+1) (r-1) 2 := by
  rw [prefix_filter_indicator hB hr hrB]
  constructor
  · simpa only [reciprocalSum, intervalMoment, pow_one] using
      moment_indicator B (Finset.Icc (q+1) (r-1)) 1
  · exact moment_indicator B (Finset.Icc (q+1) (r-1)) 2

theorem tail_moments {B : Finset ℕ} {q r k : ℕ}
    (hB : ∀ i ∈ B, q < i ∧ i ≤ k) :
    reciprocalSum 3 (B.filter (r < ·)) = intervalMoment (bitIndicator B) (r+1) k 1 ∧
    reciprocalSqSum 3 (B.filter (r < ·)) = intervalMoment (bitIndicator B) (r+1) k 2 := by
  rw [tail_filter_indicator hB]
  constructor
  · simpa only [reciprocalSum, intervalMoment, pow_one] using
      moment_indicator B (Finset.Icc (r+1) k) 1
  · exact moment_indicator B (Finset.Icc (r+1) k) 2

def intervalRatio (k q r : ℕ) (w : ℕ → ℤ) : ℝ :=
  splitCorrectionRatio (prefixWidth 3 q) (prefixWidthSq 3 q) (width 3 r)
    (intervalMoment w (q+1) (r-1) 1) (intervalMoment w (q+1) (r-1) 2)
    (intervalMoment w (r+1) k 1) (intervalMoment w (r+1) k 2)

/-- Conditions derived from a genuine active zero coordinate. No bit bound
or finite-cover assertion is assumed. -/
structure IntervalCandidate (k q r : ℕ) (w : ℕ → ℤ) : Prop where
  prefix_pos : 1 ≤ q
  after_prefix : q+2 ≤ r
  index_le : r ≤ k
  binary : ∀ i, w i = 0 ∨ w i = 1
  first : w (q+1) = 1
  linear_pos : 0 < prefixWidth 3 q - prefixWidthSq 3 q *
    (intervalMoment w (q+1) (r-1) 1 + intervalMoment w (r+1) k 1)
  square_pos : 0 < 1 + prefixWidthSq 3 q * intervalMoment w (q+1) (r-1) 2
  ratio_nonneg : 0 ≤ intervalRatio k q r w
  ratio_le_one : intervalRatio k q r w ≤ 1

theorem active_bit_shape {b m : ℕ} (hm : m < 2^b) {r : Fin (b+1)}
    (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    (∀ i ∈ bitSet b m, prefixLength b m < i ∧ i ≤ b+1) ∧
    prefixLength b m+1 ∈ bitSet b m ∧ r.val+1 ∉ bitSet b m := by
  have hafter := active_zero_after_prefix hm hr hrB
  have hm0 : m ≠ 0 := by
    intro hz
    simp [hz, prefixLength] at hafter
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨bitSet_after_prefix hm i hi, ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.succ_le_of_lt j.isLt
  · obtain ⟨j, hj, hjq⟩ := firstOne_mem hm0 hm
    exact Finset.mem_image.mpr ⟨j, hj, by omega⟩
  · intro hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    have hji : j = r := Fin.ext (by omega)
    exact hrB (hji ▸ hj)

theorem correctionRatio_interval {b m : ℕ} (hm : m < 2^b) {r : Fin (b+1)}
    (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    correctionRatio 3 b m r =
      intervalRatio (b+1) (prefixLength b m) (r.val+1) (bitIndicator (bitSet b m)) := by
  obtain ⟨hB, _, hnot⟩ := active_bit_shape hm hr hrB
  have hp := prefix_moments hB (Nat.succ_le_of_lt r.isLt) hnot
  have ht := tail_moments (r := r.val+1) hB
  rw [correctionRatio_split (by norm_num) hm]
  simp only [intervalRatio, widths, hp.1, hp.2, ht.1, ht.2]

/-- Discharge all analytic and combinatorial premises of the finite cover
directly from the counter construction, for arbitrary dimension and state. -/
theorem actual_interval_candidate {b m : ℕ} (hm : m < 2^b) {r : Fin (b+1)}
    (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    IntervalCandidate (b+1) (prefixLength b m) (r.val+1) (bitIndicator (bitSet b m)) := by
  obtain ⟨hB, hfirst, hnot⟩ := active_bit_shape hm hr hrB
  have hp := prefix_moments hB (Nat.succ_le_of_lt r.isLt) hnot
  have ht := tail_moments (r := r.val+1) hB
  have hq := (prefixLength_bounds hm).1
  have hafter := active_zero_after_prefix hm hr hrB
  have hQ : 0 < prefixWidthSq 3 (prefixLength b m) :=
    prefixWidthSq_pos (by norm_num) (by omega)
  have hJ : 0 < prefixWidth 3 (prefixLength b m) -
      prefixWidthSq 3 (prefixLength b m) * reciprocalSum 3 (bitSet b m) := by
    have hi := insertionWeight_pos (c := 3) (by norm_num) hm
    simp only [insertionWeight, projectionScale] at hi
    have := (lt_div_iff₀ hQ).mp (sub_pos.mp hi)
    nlinarith
  have hpart := reciprocalSum_partition 3 (bitSet b m) (r.val+1)
  have hb := correctionRatio_bounds (c := 3) (by norm_num) hm hr hrB
  refine ⟨hq, by omega, Nat.succ_le_of_lt r.isLt, bitIndicator_binary _,
    by simp [bitIndicator, hfirst], ?_, ?_, ?_, ?_⟩
  · rwa [hpart, hp.1, ht.1] at hJ
  · rw [← hp.2]
    exact counter_denominator_pos 3 _ _
  · rw [← correctionRatio_interval hm hr hrB]
    exact hb.1.le
  · rw [← correctionRatio_interval hm hr hrB]
    exact hb.2.le

end
end SPLP.RatioCertificate

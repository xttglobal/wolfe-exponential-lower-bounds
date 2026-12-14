/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGeometricBounds

namespace SPLP.Window.Estimates
noncomputable section

def tailFactor (ρ : ℝ) : ℝ := ρ / (1 - 2 * ρ)
def t0 (ρ : ℝ) : ℝ := 14 * ρ / 3
def phi (ρ : ℝ) : ℝ := 1 / (1 - 4 * ρ ^ 2)
def K (ρ : ℝ) : ℝ := 1 - ρ - tailFactor ρ
def U (ρ : ℝ) : ℝ := (1 + t0 ρ) * (1 + tailFactor ρ)
def U' (ρ : ℝ) : ℝ := (1 + 2 * t0 ρ * ρ) * (1 + tailFactor ρ)
/-- A deliberately weaker bound than the manuscript's L. It follows from
one uniform substitution estimate and still suffices for both ratio tests. -/
def L (ρ : ℝ) : ℝ := (1 - t0 ρ) * (1 - ρ) - (1 + t0 ρ) * tailFactor ρ
def epsilon (ρ : ℝ) : ℝ := phi ρ * t0 ρ

theorem bounded_mul {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha hb, mul_le_mul hA hB hb (ha.trans hA)⟩

theorem constant_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 10) :
    (31 / 40 ≤ K ρ) ∧
    (0 ≤ U ρ ∧ U ρ ≤ 33 / 20) ∧
    (0 ≤ U' ρ ∧ U' ρ ≤ 123 / 100) ∧
    (89 / 300 ≤ L ρ) ∧
    (0 ≤ epsilon ρ ∧ epsilon ρ ≤ 35 / 72) := by
  have hd : 0 < 1 - 2 * ρ := by linarith
  have ht : 0 ≤ t0 ρ ∧ t0 ρ ≤ 7 / 15 := by unfold t0; constructor <;> linarith
  have hr : 0 ≤ tailFactor ρ ∧ tailFactor ρ ≤ 1 / 8 := by
    constructor
    · exact div_nonneg hρ hd.le
    · apply (div_le_iff₀ hd).mpr
      linarith
  have hs : ρ ^ 2 ≤ 1 / 100 := by nlinarith
  have hpd : 0 < 1 - 4 * ρ ^ 2 := by linarith
  have hp : 0 ≤ phi ρ ∧ phi ρ ≤ 25 / 24 := by
    constructor
    · exact div_nonneg (by norm_num) hpd.le
    · apply (div_le_iff₀ hpd).mpr
      linarith
  have ht1 : 0 ≤ 1 + t0 ρ := by linarith [ht.1]
  have hr1 : 0 ≤ 1 + tailFactor ρ := by linarith [hr.1]
  have hu := bounded_mul ht1 hr1 (show 1 + t0 ρ ≤ 22 / 15 by linarith [ht.2])
    (show 1 + tailFactor ρ ≤ 9 / 8 by linarith [hr.2])
  have htr := bounded_mul ht.1 hρ ht.2 hρ1
  have hu' := bounded_mul (show 0 ≤ 1 + 2 * t0 ρ * ρ by nlinarith [htr.1]) hr1
    (show 1 + 2 * t0 ρ * ρ ≤ 82 / 75 by nlinarith [htr.2])
    (show 1 + tailFactor ρ ≤ 9 / 8 by linarith [hr.2])
  have hl1 := mul_le_mul (show (8 : ℝ) / 15 ≤ 1 - t0 ρ by linarith [ht.2])
    (show (9 : ℝ) / 10 ≤ 1 - ρ by linarith) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    (show 0 ≤ 1 - t0 ρ by linarith [ht.2])
  have hl2 := bounded_mul ht1 hr.1 (show 1 + t0 ρ ≤ 22 / 15 by linarith [ht.2]) hr.2
  have hep := bounded_mul hp.1 ht.1 hp.2 ht.2
  norm_num at hu hu' hep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold K
    linarith [hr.2]
  · simpa only [U] using hu
  · simpa only [U'] using hu'
  · unfold L
    linarith [hl2.2]
  · simpa only [epsilon] using hep

/-- Both master inequalities after multiplication by positive powers of
rho. This avoids differentiation or monotonicity claims for rational functions. -/
theorem master_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 10) :
    0 < L ρ - 2 * ρ * U' ρ ∧
    2 * ρ * (U ρ + epsilon ρ) < K ρ ∧
    4 * ρ ^ 2 * epsilon ρ * (U' ρ + 2 * ρ * U ρ) <
      K ρ * (L ρ - 2 * ρ * U' ρ) := by
  obtain ⟨hk, hu, hu', hl, he⟩ := constant_bounds hρ hρ1
  have hru := bounded_mul hρ hu.1 hρ1 hu.2
  have hru' := bounded_mul hρ hu'.1 hρ1 hu'.2
  have hgap : 19 / 375 ≤ L ρ - 2 * ρ * U' ρ := by nlinarith [hru'.2]
  have hfirst := bounded_mul hρ (add_nonneg hu.1 he.1) hρ1
    (show U ρ + epsilon ρ ≤ 769 / 360 by linarith [hu.2, he.2])
  have hright := bounded_mul he.1 (show 0 ≤ U' ρ + 2 * ρ * U ρ by nlinarith [hru.1]) he.2
    (show U' ρ + 2 * ρ * U ρ ≤ 39 / 25 by nlinarith [hu'.2, hru.2])
  have hsq : ρ ^ 2 ≤ 1 / 100 := by nlinarith
  have hright' := bounded_mul (sq_nonneg ρ) hright.1 hsq hright.2
  have hleft := mul_le_mul hk hgap (by norm_num : (0 : ℝ) ≤ 19 / 375)
    (show 0 ≤ K ρ by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [hfirst.2]
  · nlinarith [hright'.2]

theorem reciprocal_range {c : ℝ} (hc : 10 ≤ c) : 0 < c⁻¹ ∧ c⁻¹ ≤ 1 / 10 := by
  have hc0 : 0 < c := by linarith
  constructor
  · exact inv_pos.mpr hc0
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hc

theorem master_bounds_for_c {c : ℝ} (hc : 10 ≤ c) :
    0 < L c⁻¹ - 2 * c⁻¹ * U' c⁻¹ ∧
    2 * c⁻¹ * (U c⁻¹ + epsilon c⁻¹) < K c⁻¹ ∧
    4 * (c⁻¹) ^ 2 * epsilon c⁻¹ * (U' c⁻¹ + 2 * c⁻¹ * U c⁻¹) <
      K c⁻¹ * (L c⁻¹ - 2 * c⁻¹ * U' c⁻¹) :=
  master_bounds (reciprocal_range hc).1.le (reciprocal_range hc).2

end
end SPLP.Window.Estimates

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowSeparatedWidths
import SPLP.WindowCoefficientBounds

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

namespace SeparatedWidths
variable {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ} (h : SeparatedWidths d e a ρ)
include h

theorem target_bounds (F : Rows (Fin n)) (i : Fin n) :
    0 < target d e F i ∧
    ((1 - Estimates.t0 ρ) * (1 - ρ) * a) * ρ ^ i.val ≤ target d e F i ∧
    |target d e F i| ≤ ((1 + Estimates.t0 ρ) * a) * ρ ^ i.val := by
  have ht := h.t0_bounds
  have hp := abs_le.mp (h.perturbation_bound F i)
  have hn : 0 < 1 + scale d e F * F.gamma i / e i := by linarith only [hp.1, ht.2]
  have hid : target d e F i = (1 + scale d e F * F.gamma i / e i) * (e i)⁻¹ := by
    rw [target, div_eq_mul_inv]
  have hpos : 0 < target d e F i := by rw [hid]; exact mul_pos hn (inv_pos.mpr (h.window_pos i))
  refine ⟨hpos, ?_, ?_⟩
  · have hh := mul_le_mul (show 1 - Estimates.t0 ρ ≤ 1 + scale d e F * F.gamma i / e i by linarith only [hp.1])
      (h.reciprocal_lower i)
      (show 0 ≤ (1 - ρ) * (a * ρ ^ i.val) by
        exact mul_nonneg (by linarith [h.rho_le]) (mul_nonneg h.a_pos.le (pow_nonneg h.rho_pos.le _))) hn.le
    rw [hid]
    simpa only [mul_assoc] using hh
  · rw [abs_of_pos hpos, hid]
    have hh := mul_le_mul (show 1 + scale d e F * F.gamma i / e i ≤ 1 + Estimates.t0 ρ by linarith only [hp.2])
      (h.reciprocal_upper i) (inv_nonneg.mpr (h.window_pos i).le) (by linarith only [ht.1])
    simpa only [mul_assoc] using hh

theorem coefficient_lower (F : Rows (Fin n)) (i : Fin n) :
    Estimates.L ρ * a * ρ ^ i.val ≤ coefficients d e F i := by
  have hA : 0 ≤ (1 + Estimates.t0 ρ) * a := mul_nonneg (by linarith [h.t0_bounds.1]) h.a_pos.le
  have hb := solve_geometric_lower F (target d e F) hA h.rho_pos.le h.rho_half
    (fun j => (h.target_bounds F j).2.2) (fun j => (h.target_bounds F j).2.1) i
  have hid : Estimates.L ρ * a * ρ ^ i.val =
      ((1 - Estimates.t0 ρ) * (1 - ρ) * a -
        ((1 + Estimates.t0 ρ) * a) * ρ / (1 - 2 * ρ)) * ρ ^ i.val := by
    unfold Estimates.L Estimates.tailFactor
    ring
  rw [hid]
  exact hb

theorem coefficient_upper (F : Rows (Fin n)) (i : Fin n) :
    |coefficients d e F i| ≤ Estimates.U ρ * a * ρ ^ i.val := by
  have hA : 0 ≤ (1 + Estimates.t0 ρ) * a := mul_nonneg (by linarith [h.t0_bounds.1]) h.a_pos.le
  have hb := solve_geometric F (target d e F) hA h.rho_pos.le h.rho_half
    (fun j => (h.target_bounds F j).2.2) i
  have hf : 1 + Estimates.tailFactor ρ = (1 - ρ) / (1 - 2 * ρ) := by
    unfold Estimates.tailFactor
    apply (eq_div_iff h.denominator.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ h.denominator.ne']
    ring
  have hid : Estimates.U ρ * a * ρ ^ i.val =
      (((1 + Estimates.t0 ρ) * a) * (1 - ρ) / (1 - 2 * ρ)) * ρ ^ i.val := by
    rw [Estimates.U, hf]
    ring
  rw [hid]
  exact hb

theorem coefficients_pos (F : Rows (Fin n)) (i : Fin n) : 0 < coefficients d e F i := by
  obtain ⟨_, _, _, hL, _⟩ := Estimates.constant_bounds h.rho_pos.le h.rho_le
  have hp : 0 < Estimates.L ρ * a * ρ ^ i.val :=
    mul_pos (mul_pos (by linarith) h.a_pos) (pow_pos h.rho_pos _)
  exact hp.trans_le (h.coefficient_lower F i)

theorem mass_bound (F : Rows (Fin n)) : mass d e F ≤ (11 / 6 : ℝ) * a := by
  have hA : 0 ≤ (1 + Estimates.t0 ρ) * a := mul_nonneg (by linarith [h.t0_bounds.1]) h.a_pos.le
  have hb := solve_geometric_tail F (target d e F) hA h.rho_pos.le h.rho_half
    (fun j => (h.target_bounds F j).2.2) 0
  simp only [Nat.zero_le, Finset.filter_true, pow_zero, mul_one] at hb
  have hf : (1 + Estimates.t0 ρ) / (1 - 2 * ρ) ≤ (11 / 6 : ℝ) := by
    apply (div_le_iff₀ h.denominator).mpr
    linarith only [h.t0_bounds.2, h.rho_le]
  calc
    _ = ∑ j, coefficients d e F j := (coefficients_sum d e F).symm
    _ ≤ ∑ j, |coefficients d e F j| := Finset.sum_le_sum (fun j _ => le_abs_self _)
    _ ≤ ((1 + Estimates.t0 ρ) * a) / (1 - 2 * ρ) := hb
    _ = ((1 + Estimates.t0 ρ) / (1 - 2 * ρ)) * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf h.a_pos.le

theorem mass_lt_one (F : Rows (Fin n)) : mass d e F < 1 := by
  have ha : a ≤ 1 / 10 := h.a_le.trans h.rho_le
  linarith [h.mass_bound F]

/-- The positive-prefix bound also supplies a fixed objective gap later. -/
theorem point_prefix_lower (F : Rows (Fin n)) (i : π) : (19 / 30 : ℝ) ≤ point d e F (Sum.inl i) := by
  rw [point_prefix]
  have hm := mul_le_mul_of_nonneg_left (h.mass_bound F) (h.prefix_pos i).le
  have hd := h.prefix_coordinate i
  have hd' := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 11 / 6)
  nlinarith only [hm, hd', h.rho_le]

theorem isCorral (F : Rows (Fin n)) : IsCorralAt (Set.range (vertices d e F)) (point d e F) :=
  (corral_iff d h.window_ne F).mpr ⟨h.coefficients_pos F, h.mass_lt_one F⟩

end SeparatedWidths

/-- Every literal exponential window state is a corral, for every
unitriangular row pattern. No trajectory or positivity certificate is assumed. -/
theorem exponential_isCorral {c : ℝ} (hc : 10 ≤ c) (q n : ℕ) (F : Rows (Fin n)) :
    IsCorralAt (Set.range (vertices (prefixWidths c q) (windowWidths c q n) F))
      (point (prefixWidths c q) (windowWidths c q n) F) :=
  (exponential_separated hc q n).isCorral F

theorem exponential_prefix_positive {c : ℝ} (hc : 10 ≤ c) (q n : ℕ) (F : Rows (Fin n)) (i : Fin q) :
    (19 / 30 : ℝ) ≤ point (prefixWidths c q) (windowWidths c q n) F (Sum.inl i) :=
  (exponential_separated hc q n).point_prefix_lower F i

theorem exponential_scale_pos {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q) (n : ℕ) (F : Rows (Fin n)) :
    0 < scale (prefixWidths c q) (windowWidths c q n) F := by
  apply ((exponential_separated hc q n).scale_bounds F).2.2
  rw [prefixSum_widths]
  exact Counter.prefixWidth_pos (by linarith) hq

theorem exponential_terminal {c : ℝ} (hc : 10 ≤ c) (n : ℕ) (F : Rows (Fin n)) :
    point (prefixWidths c 0) (windowWidths c 0 n) F = 0 := by
  ext i
  rcases i with i | i
  · exact Fin.elim0 i
  · rw [point_window _ (exponential_separated hc 0 n).window_ne]
    simp [scale, prefixSum, prefixSq]

end
end SPLP.Window

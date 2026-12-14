/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingOrientationLaw

namespace SPLP.MatchingRandom
noncomputable section
open scoped Classical
open FiniteUniform

theorem orientation_product_on (k : ℕ) (S : Finset (Fin k)) (f : Fin k → Bool → ℝ) :
    mean (fun σ : Orders k => ∏ i ∈ S, f i (orientation σ i)) =
      ∏ i ∈ S, (f i false + f i true) / 2 := by
  have hh := orientation_product k (fun i b => if i ∈ S then f i b else 1)
  simp only [Fintype.prod_ite_mem] at hh
  have he (i : Fin k) :
      ((if i ∈ S then f i false else 1) + (if i ∈ S then f i true else 1)) / 2 =
        if i ∈ S then (f i false + f i true) / 2 else 1 := by
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [he] at hh
  simpa only [Fintype.prod_ite_mem] using hh

def bitCount {k : ℕ} (S : Finset (Fin k)) (w : Fin k → Bool) : ℕ :=
  (S.filter (fun i => w i = true)).card

theorem pow_bitCount {k : ℕ} (S : Finset (Fin k)) (w : Fin k → Bool) (a : ℝ) :
    a ^ bitCount S w = ∏ i ∈ S, if w i = true then a else 1 := by
  rw [← Finset.prod_filter]
  simp [bitCount]

/-- The probability generating function for any chosen set of pair bits. -/
theorem orientation_power_moment (k : ℕ) (S : Finset (Fin k)) (a : ℝ) :
    mean (fun σ : Orders k => a ^ bitCount S (orientation σ)) = ((1 + a) / 2) ^ S.card := by
  simp_rw [pow_bitCount]
  have hh := orientation_product_on k S (fun _ b => if b = true then a else 1)
  simpa [div_pow] using hh

theorem bitCount_image {k m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e)
    (w : Fin k → Bool) :
    bitCount (Finset.univ.image e) w = ∑ i : Fin m, if w (e i) = true then 1 else 0 := by
  rw [bitCount, Finset.card_filter, Finset.sum_image]
  intro i _ j _ hij
  exact he hij

theorem orientation_selected_moment {k m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) (a : ℝ) :
    mean (fun σ : Orders k => a ^ (∑ i : Fin m, if orientation σ (e i) = true then 1 else 0)) =
      ((1 + a) / 2) ^ m := by
  have hh := orientation_power_moment k (Finset.univ.image e) a
  simp_rw [bitCount_image e he] at hh
  simpa only [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin] using hh

end
end SPLP.MatchingRandom

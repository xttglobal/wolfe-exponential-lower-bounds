/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPriceEncoding

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- Initial minimum-norm selection also scans vertices outside the run's
starting corral. Its norms are bounded directly from the input coordinates. -/
theorem wolfe_input_norm_fraction (k : ℕ) (j : Option (Coord k)) :
    FractionBound (‖wolfeVertices k j‖^2) (2^(400000000*(k+1)^10)) := by
  have hh (r : Option (Coord k)) :=
    (wolfe_coordinate_fraction k j r).mul_two_pow (wolfe_coordinate_fraction k j r)
  have hs := FractionBound.sum_two_pow Finset.univ (fun r _ => hh r)
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  apply hs.mono_two_pow
  rw [Finset.card_univ,Fintype.card_option,coord_card]
  ring_nf
  omega

/-- Registers in an exhaustive input-price scan and its stopping test.
Partial sums over arbitrary subsets cover every coordinate summation order. -/
inductive OracleRegister (k : ℕ) (y : EuclideanSpace ℝ (Option (Coord k))) : ℝ → Prop
  | vertex (j r : Option (Coord k)) : OracleRegister k y (wolfeVertices k j r)
  | inputNormProduct (j r : Option (Coord k)) : OracleRegister k y (wolfeVertices k j r*wolfeVertices k j r)
  | inputNormPartial (j : Option (Coord k)) (S : Finset (Option (Coord k))) :
      OracleRegister k y (∑ r ∈ S, wolfeVertices k j r*wolfeVertices k j r)
  | inputNorm (j : Option (Coord k)) : OracleRegister k y (‖wolfeVertices k j‖^2)
  | initialComparison (j l : Option (Coord k)) :
      OracleRegister k y (‖wolfeVertices k j‖^2-‖wolfeVertices k l‖^2)
  | point (r : Option (Coord k)) : OracleRegister k y (y r)
  | priceProduct (j r : Option (Coord k)) : OracleRegister k y (wolfeVertices k j r*y r)
  | normProduct (r : Option (Coord k)) : OracleRegister k y (y r*y r)
  | pricePartial (j : Option (Coord k)) (S : Finset (Option (Coord k))) :
      OracleRegister k y (∑ r ∈ S, wolfeVertices k j r*y r)
  | normPartial (S : Finset (Option (Coord k))) : OracleRegister k y (∑ r ∈ S, y r*y r)
  | price (j : Option (Coord k)) : OracleRegister k y (inner ℝ (wolfeVertices k j) y)
  | norm : OracleRegister k y (‖y‖^2)
  | comparison (j l : Option (Coord k)) :
      OracleRegister k y (inner ℝ (wolfeVertices k j) y-inner ℝ (wolfeVertices k l) y)
  | stopping (j : Option (Coord k)) : OracleRegister k y (inner ℝ (wolfeVertices k j) y-‖y‖^2)

theorem wolfe_oracle_register_fraction (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m ≤ N)
    {x : ℝ} (hx : OracleRegister k (run.point m) x) :
    FractionBound x (2^(2000000000*(k+1)^10)) := by
  have hv (j r : Option (Coord k)) :
      FractionBound (wolfeVertices k j r) (2^(120000000*(k+1)^9)) :=
    (wolfe_coordinate_fraction k j r).mono_two_pow (by ring_nf; omega)
  have hy (r : Option (Coord k)) := wolfe_run_fraction_encoding k ho i run (.coordinate m hm r)
  have hn := wolfe_run_fraction_encoding k ho i run (.normSq m hm)
  have hprice := wolfe_price_fraction k ho i run m hm
  have hbase : 120000000*(k+1)^9 ≤ 2000000000*(k+1)^10 := by ring_nf; omega
  have hprod : 120000000*(k+1)^9+120000000*(k+1)^9 ≤ 2000000000*(k+1)^10 := by ring_nf; omega
  have hpartial (S : Finset (Option (Coord k))) :
      S.card*(120000000*(k+1)^9+120000000*(k+1)^9+1) ≤ 2000000000*(k+1)^10 := by
    have hc := S.card_le_univ
    rw [Fintype.card_option,coord_card] at hc
    calc
      _ ≤ (3*k+2)*(120000000*(k+1)^9+120000000*(k+1)^9+1) := Nat.mul_le_mul_right _ hc
      _ ≤ _ := by ring_nf; omega
  cases hx with
  | vertex j r => exact (hv j r).mono_two_pow hbase
  | inputNormProduct j r => exact ((hv j r).mul_two_pow (hv j r)).mono_two_pow hprod
  | inputNormPartial j S =>
    exact (FractionBound.sum_two_pow S (fun r _ => (hv j r).mul_two_pow (hv j r))).mono_two_pow (hpartial S)
  | inputNorm j => exact (wolfe_input_norm_fraction k j).mono_two_pow (by omega)
  | initialComparison j l =>
    exact ((wolfe_input_norm_fraction k j).sub_two_pow (wolfe_input_norm_fraction k l)).mono_two_pow (by ring_nf; omega)
  | point r => exact (hy r).mono_two_pow hbase
  | priceProduct j r => exact ((hv j r).mul_two_pow (hy r)).mono_two_pow hprod
  | normProduct r => exact ((hy r).mul_two_pow (hy r)).mono_two_pow hprod
  | pricePartial j S =>
    exact (FractionBound.sum_two_pow S (fun r _ => (hv j r).mul_two_pow (hy r))).mono_two_pow (hpartial S)
  | normPartial S =>
    exact (FractionBound.sum_two_pow S (fun r _ => (hy r).mul_two_pow (hy r))).mono_two_pow (hpartial S)
  | price j => exact (hprice j).mono_two_pow (by omega)
  | norm => exact hn.mono_two_pow hbase
  | comparison j l => exact ((hprice j).sub_two_pow (hprice l)).mono_two_pow (by ring_nf; omega)
  | stopping j => exact ((hprice j).sub_two_pow hn).mono_two_pow (by ring_nf; omega)

theorem wolfe_oracle_register_bits (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m ≤ N)
    {x : ℝ} (hx : OracleRegister k (run.point m) x) :
    ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3 := by
  simpa only [← Nat.mul_assoc] using (wolfe_oracle_register_fraction k ho i run m hm hx).bits_two_pow

end
end SPLP.Simplex

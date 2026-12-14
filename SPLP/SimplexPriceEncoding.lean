/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRunEncoding
import SPLP.FiniteSumEncoding

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- All input prices, not only the selected oracle price, are bounded.
This includes candidates outside the currently maintained corral. -/
theorem wolfe_price_fraction (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m ≤ N) (j : Option (Coord k)) :
    FractionBound (inner ℝ (wolfeVertices k j) (run.point m)) (2^(400000000*(k+1)^10)) := by
  have hcoord (l : Option (Coord k)) :=
    (wolfe_run_fraction_encoding k ho i run (RunScalar.coordinate m hm l)).mul_two_pow
      (wolfe_coordinate_fraction k j l)
  have hs := FractionBound.sum_two_pow Finset.univ (fun l _ => hcoord l)
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  apply hs.mono_two_pow
  rw [Finset.card_univ,Fintype.card_option,coord_card]
  ring_nf
  omega

/-- Exact input-price comparisons and every candidate's improving test
also have polynomial size, including the final stopping test. -/
theorem wolfe_price_test_encoding (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m ≤ N)
    (j l : Option (Coord k)) :
    (∃ q : ℚ, (q : ℝ) = inner ℝ (wolfeVertices k j) (run.point m) ∧
      rationalBits q ≤ 1600000000*(k+1)^10+3) ∧
    (∃ q : ℚ, (q : ℝ) = inner ℝ (wolfeVertices k j) (run.point m) -
        inner ℝ (wolfeVertices k l) (run.point m) ∧ rationalBits q ≤ 3600000000*(k+1)^10+3) ∧
    (∃ q : ℚ, (q : ℝ) = inner ℝ (wolfeVertices k j) (run.point m)-‖run.point m‖^2 ∧
      rationalBits q ≤ 3600000000*(k+1)^10+3) := by
  have hj := wolfe_price_fraction k ho i run m hm j
  have hl := wolfe_price_fraction k ho i run m hm l
  have hn := wolfe_run_fraction_encoding k ho i run (RunScalar.normSq m hm)
  have hdiff := hj.sub_two_pow hl
  have htest := hj.sub_two_pow hn
  have hdiff' := hdiff.mono_two_pow (b := 900000000*(k+1)^10) (by ring_nf; omega)
  have htest' := htest.mono_two_pow (b := 900000000*(k+1)^10) (by ring_nf; omega)
  refine ⟨?_,?_,?_⟩
  · simpa only [← Nat.mul_assoc] using hj.bits_two_pow
  · simpa only [← Nat.mul_assoc] using hdiff'.bits_two_pow
  · simpa only [← Nat.mul_assoc] using htest'.bits_two_pow

end
end SPLP.Simplex

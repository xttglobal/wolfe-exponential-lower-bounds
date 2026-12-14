/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RatioStepTrace
import SPLP.SimplexRunEncoding
import SPLP.SimplexCycleOperations

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- Every result actually executed by the ratio/update program has
polynomial encoding length at every visited stage of every legal run. -/
theorem wolfe_ratio_trace_bits (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m < N)
    (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (w : κ → ℝ)
    (hrange : Set.range p=insert (o (run.point m)) (run.corral m))
    (hp : AffineIndependent ℝ p) (hw0 : ∀ j, 0 ≤ w j) (hs : ∑ j, w j=1)
    (hw : weightedPoint p Finset.univ w=run.point m)
    (hz : ∀ j, p j=o (run.point m) → w j=0)
    (B : Finset κ) (u : κ → ℝ) (C : Finset κ) (v : κ → ℝ)
    (hvisit : MinorStage p Finset.univ w B u (run.minorCount m) C v)
    (z : κ → ℝ) (hproj : AffineProjectionOn p C z)
    {x : ℝ} (hx : x ∈ RatioScan.arithmeticTrace C v z) :
    ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3 := by
  have hb (y : ℝ) (hy : StageScalar p C v y) := wolfe_run_fraction_encoding k ho i run
    (.minor m hm κ p w hrange hp hw0 hs hw hz B u C v hvisit hy)
  have hf := RatioScan.arithmeticTrace_fraction p C v z hproj
    (hvisit.nonneg (fun j _ => hw0 j)) hb hx
  have hf' := hf.mono_two_pow (b := 2000000000*(k+1)^10) (by
    rw [Fintype.card_option,coord_card];ring_nf;omega)
  simpa only [← Nat.mul_assoc] using hf'.bits_two_pow

/-- The executed ratio/mixing trace fits the overhead already charged
in the quartic actual-cycle operation theorem. -/
theorem ratio_trace_overhead {κ : Type} [DecidableEq κ] (d : ℕ)
    (A : Finset κ) (w z : κ → ℝ) :
    (RatioScan.arithmeticTrace A w z).length+2*d*A.card ≤ minorOverhead d A.card := by
  have h := RatioScan.arithmeticTrace_length_le A w z
  unfold minorOverhead
  omega

end
end SPLP.Simplex

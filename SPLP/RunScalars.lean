/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ScalarEncoding

namespace SPLP
noncomputable section
open Encoding

/-- Scalar data throughout the exact norm-method run, including the final
nonimproving oracle test and every admissible realization of the minor loops. -/
inductive RunScalar {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N : ℕ}
    (run : WolfeRun oracle start N) : ℝ → Prop
  | coordinate (m : ℕ) (hm : m ≤ N) (i : ι) : RunScalar run (run.point m i)
  | oracleCoordinate (m : ℕ) (hm : m ≤ N) (i : ι) : RunScalar run (oracle (run.point m) i)
  | normSq (m : ℕ) (hm : m ≤ N) : RunScalar run (‖run.point m‖ ^ 2)
  | oracleInner (m : ℕ) (hm : m ≤ N) : RunScalar run (inner ℝ (oracle (run.point m)) (run.point m))
  | residual (m : ℕ) (hm : m ≤ N) :
      RunScalar run (inner ℝ (oracle (run.point m)) (run.point m) - ‖run.point m‖ ^ 2)
  | minor (m : ℕ) (hm : m < N) (κ : Type) [Fintype κ] [DecidableEq κ]
      (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ)
      (hrange : Set.range p = insert (oracle (run.point m)) (run.corral m))
      (hp : AffineIndependent ℝ p) (hw0 : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
      (hw : weightedPoint p Finset.univ w = run.point m)
      (hz : ∀ i, p i = oracle (run.point m) → w i = 0)
      (B : Finset κ) (u : κ → ℝ) (C : Finset κ) (v : κ → ℝ)
      (hvisit : MinorStage p Finset.univ w B u (run.minorCount m) C v)
      {x : ℝ} (hx : StageScalar p C v x) : RunScalar run x

def RunBinaryEncoded {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N : ℕ}
    (run : WolfeRun oracle start N) (L : ℕ) : Prop :=
  ∀ x, RunScalar run x → ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ L

theorem WolfeRun.scalar_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) (hshort : ∀ m < N, run.minorCount m ≤ 2)
    {x : ℝ} (hx : RunScalar run x) : FractionBound x (scalarHeight c (Fintype.card ι)) := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hstage := run.stages_encoded hc hd hH hHc hstart horacle hshort
  have hsmall : H ≤ stageHeight c (Fintype.card ι) := hHc.trans
    (pow_le_pow_right₀ (by omega : 1 ≤ c) (by
      have hh : Fintype.card ι ≤ Fintype.card ι ^ 2 := by nlinarith
      omega))
  have hv (m : ℕ) : CommonFractionBound (fun i => oracle (run.point m) i) (stageHeight c (Fintype.card ι)) :=
    ((horacle _).common hH).mono hsmall
  have hb := scalar_heights hc hd
  cases hx with
  | coordinate m hm i => exact ((hstage.1 m hm).coordinate i).mono hb.1
  | oracleCoordinate m _ i => exact ((hv m).coordinate i).mono hb.1
  | normSq m hm =>
    rw [← real_inner_self_eq_norm_sq]
    exact ((hstage.1 m hm).inner (hstage.1 m hm)).mono hb.2.1
  | oracleInner m hm => exact ((hv m).inner (hstage.1 m hm)).mono hb.2.1
  | residual m hm =>
    rw [← real_inner_self_eq_norm_sq]
    have he := ((hv m).inner (hstage.1 m hm)).sub ((hstage.1 m hm).inner (hstage.1 m hm))
    exact he.mono (by simpa only [pow_two, Nat.mul_assoc] using hb.2.2)
  | @minor m hm κ hκ hdec p w hrange hp hw0 hs hw hz B u C v hvisit x hx =>
    have he := hstage.2 m hm κ hκ hdec p w hrange hp hw0 hs hw hz B u C v hvisit
    apply he.scalar hc hd _ hx
    intro i _
    have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
    have hint : IntegerVectorBound (p i) H := by
      rcases hi with hi | hi
      · rw [hi]; exact horacle _
      · exact run.integer_vertices hstart horacle hm.le _ hi
    exact (hint.common hH).mono hsmall

/-- A concrete bit bound for all semantic scalar data in every short-cycle
run on integer vertices of height at most c^d. This is independent of N. -/
theorem WolfeRun.binary_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) (hshort : ∀ m < N, run.minorCount m ≤ 2) :
    RunBinaryEncoded run (1600 * (c.log2 + 1) * Fintype.card ι ^ 2 + 3) := by
  intro x hx
  have he : 2 * (c.log2 + 1) * (800 * Fintype.card ι ^ 2) + 3 =
      1600 * (c.log2 + 1) * Fintype.card ι ^ 2 + 3 := by ring
  simpa only [he] using (run.scalar_encoding hc hd hH hHc hstart horacle hshort hx).binary_encoding
    (le_refl (c ^ (800 * Fintype.card ι ^ 2)))

end
end SPLP

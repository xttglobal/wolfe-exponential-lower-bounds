/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GeneralStageEncoding
import SPLP.RunScalars

namespace SPLP
noncomputable section
open Encoding

/-- Every actual correction stage, with all legal numbers of deletions. -/
theorem WolfeRun.stages_general_encoded {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) :
    RunStageEncoded run (stageHeight (c^(Fintype.card ι+1)) (Fintype.card ι)) := by
  have hcc : c ≤ c^(Fintype.card ι+1) := Nat.le_self_pow (by omega) c
  have hc' := hc.trans hcc
  have hHc' := hHc.trans (Nat.pow_le_pow_left hcc (Fintype.card ι))
  have hnum := short_stage_heights hc' hd hHc'
  refine ⟨fun m hm => (run.completed_encoding hH hstart horacle hm).mono (hnum.1.trans hnum.2.1), ?_⟩
  intro m hm κ hκ hdec p w hrange hp hw0 hs hw hz B u C v hvisit
  have hint : ∀ i ∈ (Finset.univ : Finset κ), IntegerVectorBound (p i) H := by
    intro i _
    have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hrange ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact horacle _
    · exact run.integer_vertices hstart horacle hm.le _ hi
  have hwe := run.warm_encoding hH hstart horacle hm p w hrange hp hs hw hz
  exact (minor_stage_general_encoding hH hint hp (hwe.comp Subtype.val)
    (fun i _ => hw0 i) hvisit).mono (generalStageHeight_le_stageHeight hc hd hHc)

theorem WolfeRun.scalar_encoding_of_stages {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) (hstage : RunStageEncoded run (stageHeight c (Fintype.card ι)))
    {x : ℝ} (hx : RunScalar run x) : FractionBound x (scalarHeight c (Fintype.card ι)) := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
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

/-- Uniform polynomial bit length for every semantic scalar in an actual
integer-input Wolfe run. Neither duration nor a short-cycle assumption
occurs in the bound. Solver implementation temporaries are separate. -/
theorem WolfeRun.general_binary_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N H c : ℕ}
    (run : WolfeRun oracle start N) (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι)
    (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) :
    RunBinaryEncoded run (1600*(c.log2+1)*Fintype.card ι^2*(Fintype.card ι+1)+3) := by
  have hcc : c ≤ c^(Fintype.card ι+1) := Nat.le_self_pow (by omega) c
  have hc' := hc.trans hcc
  have hHc' := hHc.trans (Nat.pow_le_pow_left hcc (Fintype.card ι))
  have hs := run.stages_general_encoded hc hd hH hHc hstart horacle
  intro x hx
  have he := run.scalar_encoding_of_stages hc' hd hH hHc' hstart horacle hs hx
  have hh : scalarHeight (c^(Fintype.card ι+1)) (Fintype.card ι) =
      c^((Fintype.card ι+1)*(800*Fintype.card ι^2)) := by rw [scalarHeight,← pow_mul]
  rw [hh] at he
  have hb := he.binary_encoding (le_refl _)
  have hid : 2*(c.log2+1)*((Fintype.card ι+1)*(800*Fintype.card ι^2))+3 =
      1600*(c.log2+1)*Fintype.card ι^2*(Fintype.card ι+1)+3 := by ring
  simpa only [hid] using hb

end
end SPLP
